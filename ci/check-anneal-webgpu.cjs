const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const { test } = require('node:test');
const path = require('node:path');
const source = fs.readFileSync(path.join(__dirname, '../source/js/anneal-listen-worker.mjs'), 'utf8');

// Exercise the real worker protocol; replace only external model and GPU APIs.
function worker({ fp16 = true, adapterError, failLoad, failRun, failLater } = {}) {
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
    navigator: { gpu: { async requestAdapter() {
      if (adapterError) throw Error('no adapter');
      return { features: new Set(fp16 ? ['shader-f16'] : []) };
    } } },
    postMessage: (data) => messages.push(data) };
  vm.runInNewContext(source.replace('await import(moduleUrl)', 'fixture'), ctx);
  return { calls, messages, async start() { await ctx.self.onmessage({ data: { type: 'start', paragraphs: ['One.'] } }); },
    async pull() { await ctx.self.onmessage({ data: { type: 'pull' } }); } };
}
const gpu = ['webgpu', 'fp16'], cpu = ['wasm', 'q8'];
test('uses FP16 WebGPU when supported and reuses model', async () => {
  const w = worker(); await w.start(); await w.pull(); await w.pull(); await w.start(); await w.pull();
  assert.deepEqual(w.calls, [gpu]); assert.equal(w.messages.at(-1).type, 'audio');
});
for (const opts of [{ fp16: false }, { adapterError: true }]) test('uses only q8 WASM without usable shader-f16: '+JSON.stringify(opts), async () => {
  const w = worker(opts); await w.start(); await w.pull();
  assert.deepEqual(w.calls, [cpu]); assert.equal(w.messages.at(-1).type, 'audio');
});
for (const opts of [{ failLoad: true }, { failRun: true }]) test('falls back to WASM before audio when GPU fails: '+JSON.stringify(opts), async () => {
  const w = worker(opts); await w.start(); await w.pull();
  assert.deepEqual(w.calls, [gpu, cpu]); assert.equal(w.messages.at(-1).type, 'audio');
  assert.ok(w.messages.some(m => m.type === 'download' && m.percent === 50));
  assert.ok(!w.messages.some(m => m.type === 'error'));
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
