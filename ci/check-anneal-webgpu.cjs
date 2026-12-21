const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const { test } = require('node:test');
const path = require('node:path');
const source = fs.readFileSync(path.join(__dirname, '../source/js/anneal-listen-worker.mjs'), 'utf8');

// Exercise the real worker protocol; replace only external model and GPU APIs.
function worker({ failLoad, failRun, failLater } = {}) {
  const calls = [], messages = [];
  class TextSplitterStream { push() {} flush() {} close() {} }
  const KokoroTTS = { async from_pretrained(_id, { device, dtype, progress_callback }) {
    calls.push([device, dtype]);
    if (device === 'webgpu' && failLoad) throw Error('GPU init');
    progress_callback({ file: 'model.onnx', status: 'progress', loaded: 2, total: 4 });
    return { async *stream() {
      if (device === 'webgpu' && failRun) throw Error('GPU inference');
      yield { audio: { audio: [0.1], sampling_rate: 24000 } };
      if (device === 'webgpu' && failLater) throw Error('GPU lost after audio');
    } };
  } };
  const ctx = { self: {}, fixture: { KokoroTTS, TextSplitterStream }, console: { warn() {}, error() {} },
    postMessage: (data) => messages.push(data) };
  vm.runInNewContext(source.replace('await import(moduleUrl)', 'fixture'), ctx);
  return { calls, messages, async start() { await ctx.self.onmessage({ data: { type: 'start', paragraphs: ['One.'] } }); },
    async pull() { await ctx.self.onmessage({ data: { type: 'pull' } }); } };
}
const gpu = ['webgpu', 'fp32'];
test('uses only FP32 WebGPU and reuses the loaded model', async () => {
  const w = worker(); await w.start(); await w.pull(); await w.pull(); await w.start(); await w.pull();
  assert.deepEqual(w.calls, [gpu]); assert.equal(w.messages.at(-1).type, 'audio');
});
for (const opts of [{ failLoad: true }, { failRun: true }]) test('never retries on CPU: '+JSON.stringify(opts), async () => {
  const w = worker(opts); await w.start(); await w.pull();
  assert.deepEqual(w.calls, [gpu]); assert.equal(w.messages.at(-1).type, 'error');
});

test('does not repeat spoken text if WebGPU fails mid-article', async () => {
  const w = worker({ failLater: true });
  await w.start();
  await w.pull();
  assert.equal(w.messages.at(-1).type, 'audio');
  await w.pull();
  assert.deepEqual(w.calls, [gpu]);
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
for (const [label, adapter] of [
  ['no WebGPU', undefined],
  ['no adapter', { async requestAdapter() { return null; } }],
  ['adapter probe fails', { async requestAdapter() { throw Error('adapter failed'); } }],
]) test('keeps the player hidden with '+label, async () => {
  const { player, init } = page(adapter);
  await init();
  assert.equal(player.hidden, true);
});

test('shows the player only after confirming WebGPU, even without shader-f16', async () => {
  let resolve;
  const { player, init } = page({ requestAdapter: () => new Promise(ok => { resolve = ok; }) });
  const result = init();
  assert.equal(player.hidden, true);
  assert.equal(typeof resolve, 'function');
  resolve({ features: new Set() });
  await result;
  assert.equal(player.hidden, false);
});

for (const pathname of ['/google-anneal/', '/lean-4/', '/anthropic-rattle/', '/2027/', '/future-article/', '/another-article']) {
  test('mounts an opted-in article independently of its URL: ' + pathname, async () => {
    const { player, init } = page({ async requestAdapter() { return {}; } }, { pathname });
    await init();
    assert.equal(player.hidden, false);
  });
}

test('does not request WebGPU on pages without the player markup', async () => {
  let probes = 0;
  const { player, init } = page({ async requestAdapter() { probes++; return {}; } }, {
    pathname: '/future-article/', hasPlayer: false,
  });
  await init();
  assert.equal(probes, 0);
  assert.equal(player.hidden, true);
});

test('keeps new articles hidden without a usable WebGPU adapter', async () => {
  const { player, init } = page({ async requestAdapter() { return null; } }, { pathname: '/2027/' });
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
