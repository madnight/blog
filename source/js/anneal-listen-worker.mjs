const runtimeUrl = new URL('./mesmer-heart-v3/paradee.mjs', import.meta.url);
const weightsUrl = new URL('./mesmer-heart-v3/models/v3.pdn', import.meta.url);
// Size of the pinned, decoded asset; Content-Length may be compressed or absent.
const weightsBytes = 929992;
let enginePromise;
let stream;
let busy = false;

async function downloadWeights() {
  const response = await fetch(weightsUrl);
  if (!response.ok || !response.body) throw new Error('Voice model could not be loaded');
  const bytes = new Uint8Array(weightsBytes);
  const reader = response.body.getReader();
  let offset = 0;
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      bytes.set(value, offset);
      offset += value.byteLength;
      postMessage({ type: 'download', percent: 100 * offset / weightsBytes });
    }
  } finally {
    await reader.cancel();
  }
  if (offset !== weightsBytes) throw new Error('Voice model download was incomplete');
  return bytes;
}

function loadEngine() {
  enginePromise ??= (async () => {
    const [{ loadParadee }, model] = await Promise.all([import(runtimeUrl), downloadWeights()]);
    postMessage({ type: 'prepare' });
    // The pinned Mesmer runtime uses CPU WASM, including the built-in G2P frontend.
    return loadParadee({ model });
  })().catch(error => {
    enginePromise = undefined;
    throw error;
  });
  return enginePromise;
}

async function* articleAudio(engine, paragraphs) {
  const sampleRate = engine.sampleRate;
  let pieces = [], length = 0;
  function pack() {
    const samples = new Float32Array(length);
    let offset = 0;
    for (const piece of pieces) {
      samples.set(piece, offset);
      offset += piece.length;
    }
    pieces = [];
    length = 0;
    return { samples, sampleRate };
  }
  for (const paragraph of paragraphs) {
    // Limit unpunctuated code and other unusually long blocks before phonemizing.
    for (const text of paragraph.match(/\S+(?:\s+\S+){0,79}/g) ?? []) {
      for await (const piece of engine.stream(text)) {
        if (!piece.length) continue;
        pieces.push(piece);
        length += piece.length;
        // Batch very short engine frames before transfer, without waiting a sentence.
        if (length >= sampleRate) yield pack();
      }
    }
  }
  if (length) yield pack();
}

self.onmessage = async ({ data }) => {
  if (busy) return;
  busy = true;
  try {
    if (data.type === 'start') {
      const engine = await loadEngine();
      stream = articleAudio(engine, data.paragraphs);
      postMessage({ type: 'ready' });
    } else if (data.type === 'pull' && stream) {
      const { value, done } = await stream.next();
      if (done) {
        stream = undefined;
        postMessage({ type: 'done' });
      } else {
        const { samples, sampleRate } = value;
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
