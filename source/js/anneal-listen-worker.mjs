const modelId = 'onnx-community/Kokoro-82M-v1.0-ONNX';
const moduleUrl = 'https://cdn.jsdelivr.net/npm/kokoro-js@1.2.1/dist/kokoro.web.js';
let modelPromise;
let backend;
let stream;
let busy = false;

const gpu = { device: 'webgpu', dtype: 'fp16' };
const cpu = { device: 'wasm', dtype: 'q8' };

async function selectBackend() {
  try {
    const adapter = await navigator.gpu?.requestAdapter();
    if (adapter?.features.has('shader-f16')) return gpu;
  } catch {
    // WebGPU can be exposed even when no usable adapter is available.
  }
  return cpu;
}

function loadModel(KokoroTTS) {
  modelPromise ??= KokoroTTS.from_pretrained(modelId, {
    ...backend,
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

async function* narrate(KokoroTTS, TextSplitterStream, paragraphs) {
  backend ??= await selectBackend();
  let producedAudio = false;
  while (true) {
    try {
      const model = await loadModel(KokoroTTS);
      const input = new TextSplitterStream();
      // Flush at paragraph boundaries, including text without sentence punctuation.
      for (const paragraph of paragraphs) {
        // Bound unusually long prose, code, or reference blocks before inference.
        for (const part of paragraph.match(/\S+(?:\s+\S+){0,79}/g) ?? []) {
          input.push(part);
          input.flush();
        }
      }
      input.close();
      postMessage({ type: 'prepare' });
      for await (const chunk of model.stream(input, { voice: 'af_heart' })) {
        producedAudio = true;
        yield chunk;
      }
      return;
    } catch (error) {
      // Only restart before playback to avoid repeating already spoken text.
      if (backend !== gpu || producedAudio) throw error;
      console.warn('Article audio: WebGPU unavailable, trying CPU.', error);
      backend = cpu;
      modelPromise = undefined;
    }
  }
}

self.onmessage = async ({ data }) => {
  if (busy) return;
  busy = true;
  try {
    if (data.type === 'start') {
      const { KokoroTTS, TextSplitterStream } = await import(moduleUrl);
      stream = narrate(KokoroTTS, TextSplitterStream, data.paragraphs);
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
