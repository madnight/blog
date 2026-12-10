const modelId = 'onnx-community/Kokoro-82M-v1.0-ONNX';
const moduleUrl = 'https://cdn.jsdelivr.net/npm/kokoro-js@1.2.1/dist/kokoro.web.js';
let modelPromise;
let stream;
let busy = false;

function loadModel(KokoroTTS) {
  modelPromise ??= KokoroTTS.from_pretrained(modelId, {
    device: 'webgpu',
    dtype: 'fp16',
    revision: '468588286ebb2dd77c25b9771e5d165896538cce',
    progress_callback(event) {
      // The callback reports individual files. Meter only the ONNX weights.
      if (!event.file?.endsWith('.onnx')) return;
      if (event.status === 'progress' && event.total > 0) {
        postMessage({ type: 'download', percent: Math.min(100, 100 * event.loaded / event.total) });
      } else if (event.status === 'done') {
        postMessage({ type: 'prepare' });
      }
    },
  }).catch(error => {
    modelPromise = undefined;
    throw error;
  });
  return modelPromise;
}

self.onmessage = async ({ data }) => {
  if (busy) return;
  busy = true;
  try {
    if (data.type === 'start') {
      const { KokoroTTS, TextSplitterStream } = await import(moduleUrl);
      const model = await loadModel(KokoroTTS);
      const input = new TextSplitterStream();
      // Flush at paragraph boundaries, including text without sentence punctuation.
      for (const paragraph of data.paragraphs) {
        // Bound unusually long prose, code, or reference blocks before inference.
        for (const part of paragraph.match(/\S+(?:\s+\S+){0,79}/g) ?? []) {
          input.push(part);
          input.flush();
        }
      }
      input.close();
      stream = model.stream(input, { voice: 'af_heart' })[Symbol.asyncIterator]();
      postMessage({ type: 'prepare' });
      postMessage({ type: 'ready' });
    } else if (data.type === 'pull' && stream) {
      const { value, done } = await stream.next();
      if (done) {
        stream = undefined;
        postMessage({ type: 'done' });
      } else {
        const { audio: { audio, sampling_rate: sampleRate } } = value;
        const samples = Float32Array.from(audio);
        postMessage({ type: 'audio', samples, sampleRate }, [samples.buffer]);
      }
    }
  } catch (error) {
    stream = undefined;
    console.error('Article audio:', error);
    postMessage({ type: 'error' });
  } finally {
    busy = false;
  }
};
