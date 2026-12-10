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
const gpu = ['webgpu', 'fp16'];
test('uses only FP16 WebGPU and reuses the loaded model', async () => {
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
function page(gpu) {
  const button = { addEventListener(name) { assert.equal(name, 'click'); } };
  const player = { hidden: true, querySelector(selector) { return selector === 'button' ? button : {}; } };
  let init;
  vm.runInNewContext(pageSource.replace('import.meta.url', '"https://test.example/js/anneal-listen.mjs"'), {
    document: { readyState: 'loading', querySelector: () => player },
    window: { AudioContext: function() {}, Worker: function() { throw Error('Model worker must stay lazy'); },
      addEventListener(_type, listener) { init = listener; } },
    navigator: { gpu }, location: { pathname: '/google-anneal/' },
  });
  return { player, init };
}
for (const [label, adapter] of [
  ['no WebGPU', undefined],
  ['no adapter', { async requestAdapter() { return null; } }],
  ['no FP16 shaders', { async requestAdapter() { return { features: new Set() }; } }],
  ['adapter probe fails', { async requestAdapter() { throw Error('adapter failed'); } }],
]) test('keeps the player hidden with '+label, async () => {
  const { player, init } = page(adapter);
  await init();
  assert.equal(player.hidden, true);
});

test('shows the player only after confirming FP16 WebGPU', async () => {
  let resolve;
  const { player, init } = page({ requestAdapter: () => new Promise(ok => { resolve = ok; }) });
  const result = init();
  assert.equal(player.hidden, true);
  assert.equal(typeof resolve, 'function');
  resolve({ features: new Set(['shader-f16']) });
  await result;
  assert.equal(player.hidden, false);
});
