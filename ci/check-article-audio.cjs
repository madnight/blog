const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const { test } = require('node:test');
const path = require('node:path');
const source = fs.readFileSync(path.join(__dirname, '../source/js/anneal-listen-worker.mjs'), 'utf8');

function worker({ failLoad, failRun } = {}) {
  const calls = [], messages = [];
  const fixture = { async loadParadee(opts) {
    calls.push(opts);
    if (failLoad) throw Error('CPU init failed');
    return { sampleRate: 24000, async *stream(text) {
      yield new Float32Array(5000).fill(text === 'First.' ? 0.1 : 0.2);
      if (failRun) throw Error('CPU synthesis failed');
      yield new Float32Array(19000).fill(0.3);
    } };
  } };
  let downloads = 0;
  const ctx = { self: {}, fixture, URL, Uint8Array, Float32Array, console: { error() {} },
    postMessage: (data) => messages.push(data),
    async fetch() {
      downloads++;
      let sent = false;
      return { ok: true, body: { getReader: () => ({ async read() {
        if (sent) return { done: true };
        sent = true;
        return { done: false, value: new Uint8Array(929992) };
      }, async cancel() {} }) } };
    } };
  vm.runInNewContext(source.replaceAll('import.meta.url', '"https://test.example/js/worker.mjs"')
    .replace('import(runtimeUrl)', 'Promise.resolve(fixture)'), ctx);
  const send = async (type, extra) => await ctx.self.onmessage({ data: { type, ...extra } });
  return { calls, messages, downloads: () => downloads, start: () => send('start', {paragraphs: ['First.', 'Second.']}), pull: () => send('pull') };
}

test('loads Mesmer once, reports real weight progress and streams paragraphs in sequence', async () => {
  const w = worker(); await w.start();
  assert.equal(w.downloads(), 1);
  assert.equal(w.calls.length, 1);
  assert.ok(w.calls[0].model instanceof Uint8Array);
  assert.equal(w.messages.find(m => m.type === 'download').percent, 100);
  assert.equal(w.messages.at(-1).type, 'ready');
  await w.pull(); await w.pull(); await w.pull();
  const audio = w.messages.filter(m => m.type === 'audio');
  assert.equal(audio.length, 2);
  assert.equal(audio[0].samples.length, 24000);
  assert.equal(audio[0].sampleRate, 24000);
  assert.ok(audio[0].samples[0] < audio[1].samples[0]);
  assert.equal(w.messages.at(-1).type, 'done');
  await w.start();
  assert.equal(w.downloads(), 1);
  assert.equal(w.calls.length, 1);
});

for (const opts of [{ failLoad: true }, { failRun: true }]) test('reports an engine failure: '+JSON.stringify(opts), async () => {
  const w = worker(opts); await w.start(); await w.pull();
  assert.equal(w.messages.at(-1).type, 'error');
});

const pageSource = fs.readFileSync(path.join(__dirname, '../source/js/anneal-listen.mjs'), 'utf8');
function page(gpu, { pathname = '/google-anneal/', hasPlayer = true } = {}) {
  const button = { addEventListener(name) { assert.equal(name, 'click'); } };
  const player = { hidden: true, querySelector(selector) { return selector === 'button' ? button : {}; } };
  let init;
  vm.runInNewContext(pageSource.replace('import.meta.url', '"https://test.example/js/anneal-listen.mjs"'), {
    document: { readyState: 'loading', querySelector: () => hasPlayer ? player : null },
    window: { AudioContext: function() {}, Worker: function() { throw Error('Model worker must stay lazy'); },
      addEventListener(_type, listener) { init = listener; } },
    navigator: { gpu }, location: { pathname },
  });
  return { player, init };
}
for (const pathname of ['/google-anneal/', '/lean-4/', '/anthropic-rattle/', '/2027/', '/future-article/']) {
  test('mounts an opted-in article with no WebGPU and no model download: ' + pathname, async () => {
    const { player, init } = page(undefined, { pathname });
    await init();
    assert.equal(player.hidden, false);
  });
}

test('does not probe WebGPU', async () => {
  let probes = 0;
  const { player, init } = page({ async requestAdapter() { probes++; throw Error('No GPU'); } });
  await init();
  assert.equal(probes, 0);
  assert.equal(player.hidden, false);
});

test('does not mount an article that did not opt in', async () => {
  const { player, init } = page(undefined, { hasPlayer: false });
  await init();
  assert.equal(player.hidden, true);
});

function playback() {
  const button = { addEventListener(_name, callback) { this.click = callback; }, setAttribute() {} };
  const progress = { removeAttribute() {} };
  const status = {};
  const paragraph = { parentElement: { closest() { return null; } }, matches() { return false; }, textContent: 'A sentence.' };
  const player = { querySelector: s => s === 'button' ? button : s === 'progress' ? progress : status,
    parentElement: { cloneNode: () => ({ querySelectorAll: s => s.startsWith('h2') ? [paragraph] : [] }) } };
  const scheduled = [], messages = [];
  let worker, audio;
  class AudioContext {
    constructor() { audio = this; this.currentTime = 0; }
    async resume() {}
    async suspend() {}
    createBuffer(_channels, length, rate) { return { duration: length / rate, copyToChannel() {} }; }
    createBufferSource() { return { connect() {}, disconnect() {}, stop() {},
      start(at) { this.at = at; scheduled.push(this); } }; }
  }
  class Worker { constructor() { worker = this; } postMessage(data) { messages.push(data.type); } terminate() {} }
  vm.runInNewContext(pageSource.replace('import.meta.url', '"https://test.example/script"') + '\nmount(player);', {
    player, document: { readyState: 'loading' }, window: { AudioContext, addEventListener() {} }, Worker, URL,
  });
  return { button, progress, status, scheduled, messages,
    download(percent) { worker.onmessage({ data: { type: 'download', percent } }); },
    async start() { await button.click(); worker.onmessage({ data: { type: 'ready' } }); },
    chunk(seconds) { worker.onmessage({ data: { type: 'audio', samples: { length: seconds * 24000 }, sampleRate: 24000 } }); },
    done() { worker.onmessage({ data: { type: 'done' } }); },
    drain() { for (const source of [...scheduled]) {
      audio.currentTime = source.at + source.buffer.duration;
      source.onended?.();
    } },
  };
}

test('buffers at startup and queues beyond two short chunks without gaps', async () => {
  const p = playback(); await p.start();
  p.chunk(2); p.chunk(2);
  assert.equal(p.scheduled.length, 0);
  p.chunk(2); p.chunk(2); p.chunk(2); p.chunk(2);
  assert.equal(p.scheduled.length, 6);
  assert.equal(p.status.textContent, '');
  assert.match(p.button.textContent, /Pause$/);
  assert.equal(p.messages.filter(x => x === 'pull').length, 6);
  for (let i = 1; i < p.scheduled.length; i++) {
    assert.equal(p.scheduled[i].at, p.scheduled[i - 1].at + 2);
  }
});

test('plays a short article even if it ends before the startup buffer fills', async () => {
  const p = playback(); await p.start();
  p.chunk(2);
  assert.equal(p.scheduled.length, 0);
  p.done();
  assert.equal(p.scheduled.length, 1);
  p.drain();
  assert.equal(p.status.textContent, 'Finished');
});

test('rebuilds the buffer after running out of audio', async () => {
  const p = playback(); await p.start();
  p.chunk(5);
  p.drain();
  assert.equal(p.status.textContent, 'Buffering audio…');
  p.chunk(2);
  assert.equal(p.scheduled.length, 1);
  p.chunk(3);
  assert.equal(p.scheduled.length, 3);
  assert.equal(p.status.textContent, '');
  assert.match(p.button.textContent, /Pause$/);
});

test('still requests the next chunk when one long chunk exceeds lookahead', async () => {
  const p = playback(); await p.start();
  p.chunk(20);
  assert.equal(p.messages.filter(x => x === 'pull').length, 2);
});

test('shows engine preparation progress and uses only the button during playback', async () => {
  const p = playback();
  await p.start();
  assert.equal(p.status.textContent, 'Preparing neural text-to-speech engine…');
  p.download(42.8);
  assert.equal(p.status.textContent, 'Preparing neural text-to-speech engine: 42%');
  assert.equal(p.progress.value, 42);

  p.chunk(5);
  assert.equal(p.status.textContent, '');
  assert.equal(p.progress.hidden, true);
  assert.match(p.button.textContent, /Pause$/);
  await p.button.click();
  assert.match(p.button.textContent, /Resume$/);
  assert.equal(p.status.textContent, '');
  await p.button.click();
  assert.match(p.button.textContent, /Pause$/);
  assert.equal(p.status.textContent, '');
});
