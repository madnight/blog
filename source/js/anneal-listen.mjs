const AudioContext = window.AudioContext || window.webkitAudioContext;
const ENGINE_PREPARATION = 'Preparing neural text-to-speech engine';
const START_BUFFER_SECONDS = 5;
const LOOKAHEAD_SECONDS = 12;
const MAX_BUFFER_CHUNKS = 16;

async function initialize() {
  const player = document.querySelector('[data-anneal-listen]');
  if (!player || !/^\/(?:google-anneal|lean-4|anthropic-rattle)\/?$/.test(location.pathname) || !AudioContext || !window.Worker) return;
  let adapter;
  try {
    adapter = await navigator.gpu?.requestAdapter();
  } catch {
    // An exposed WebGPU API does not guarantee a usable adapter.
    return;
  }
  if (adapter) mount(player);
}

// The theme rewrites document.body in a document-level DOMContentLoaded handler.
// Mount at the window's bubbling phase, after that replacement.
if (document.readyState === 'complete') initialize();
else window.addEventListener('DOMContentLoaded', initialize, { once: true });

function collectParagraphs(player) {
  const article = player.parentElement.cloneNode(true);
  article.querySelectorAll(
    '[data-anneal-listen], script, style, link, .markdownIt-Anchor, ' +
    'sup:has(a[rel="footnote"]), .footnote-backref, ' +
    'figure.highlight span[id^="L"], figure.highlight .gutter, .katex-html, svg'
  ).forEach(node => node.remove());
  // MathML already has visible text; don't duplicate it with the TeX annotation.
  article.querySelectorAll('math annotation').forEach(node => node.remove());
  const blocks = 'h2, h3, h4, h5, h6, p, pre, li, tr, figcaption';
  return [...article.querySelectorAll(blocks)]
    .filter(node => !node.parentElement.closest(blocks))
    .map(node => {
      const text = node.matches('tr')
        ? [...node.cells].map(cell => cell.textContent.trim()).join('. ')
        : node.textContent;
      return text.replace(/\s+/g, ' ').trim();
    })
    .filter(Boolean);
}

function mount(player) {
  const button = player.querySelector('button');
  const progress = player.querySelector('progress');
  const status = player.querySelector('[role="status"]');
  let context, worker, session;
  player.hidden = false;

  function setButton(label) {
    const symbol = label === 'Pause' ? '⏸' : '▶';
    button.textContent = symbol + ' ' + label;
    button.setAttribute('aria-label', label === 'Listen to the article' ? label : label + ' article');
    button.hidden = false;
  }

  function showLoading(message) {
    button.hidden = true;
    progress.removeAttribute('value');
    progress.hidden = false;
    status.textContent = message;
  }

  function finish(state, failed = false) {
    if (session !== state) return;
    session = undefined;
    for (const source of state.sources) {
      source.onended = null;
      source.stop();
      source.disconnect();
    }
    if (failed) {
      worker?.terminate();
      worker = undefined;
    }
    progress.hidden = true;
    status.textContent = failed ? 'Audio could not start. Try again.' : 'Finished';
    setButton('Listen to the article');
  }

  function pull(state) {
    if (session !== state || state.pending || state.done) return;
    const queuedSeconds = Math.max(0, state.nextAt - context.currentTime) + state.bufferedSeconds;
    // A single long chunk still needs a successor before it ends.
    if (state.sources.size + state.buffers.length >= MAX_BUFFER_CHUNKS ||
        (state.sources.size >= 2 && queuedSeconds >= LOOKAHEAD_SECONDS)) return;
    state.pending = true;
    worker.postMessage({ type: 'pull' });
  }

  function schedule(state, buffer) {
    const source = context.createBufferSource();
    source.buffer = buffer;
    source.connect(context.destination);
    const at = Math.max(context.currentTime + 0.02, state.nextAt);
    state.nextAt = at + buffer.duration;
    state.sources.add(source);
    source.onended = () => {
      source.disconnect();
      state.sources.delete(source);
      if (session !== state) return;
      if (!state.sources.size) {
        if (state.done) return finish(state);
        state.playing = false;
        state.nextAt = 0;
        showLoading('Buffering audio…');
      }
      pull(state);
    };
    source.start(at);
  }

  function startBufferedPlayback(state) {
    if (!state.buffers.length || (!state.done && state.bufferedSeconds < START_BUFFER_SECONDS &&
        state.buffers.length < MAX_BUFFER_CHUNKS)) return;
    for (const buffer of state.buffers) schedule(state, buffer);
    state.buffers.length = 0;
    state.bufferedSeconds = 0;
    state.playing = true;
    progress.hidden = true;
    status.textContent = '';
    setButton('Pause');
  }

  function receive({ data }) {
    const state = session;
    if (!state) return;
    switch (data.type) {
      case 'download': {
        const percent = Math.floor(data.percent);
        if (!progress.hidden && progress.value === percent) break;
        progress.hidden = false;
        progress.value = percent;
        status.textContent = ENGINE_PREPARATION + ': ' + percent + '%';
        break;
      }
      case 'prepare':
        showLoading('Starting streaming…');
        break;
      case 'ready':
        pull(state);
        break;
      case 'error':
        finish(state, true);
        break;
      case 'done':
        state.done = true;
        state.pending = false;
        try {
          startBufferedPlayback(state);
          if (!state.sources.size) finish(state);
        } catch {
          finish(state, true);
        }
        break;
      case 'audio': {
        state.pending = false;
        try {
          const buffer = context.createBuffer(1, data.samples.length, data.sampleRate);
          buffer.copyToChannel(data.samples, 0);
          if (state.playing) {
            schedule(state, buffer);
          } else {
            state.buffers.push(buffer);
            state.bufferedSeconds += buffer.duration;
            status.textContent = 'Buffering audio…';
            startBufferedPlayback(state);
          }
          pull(state);
        } catch {
          finish(state, true);
        }
        break;
      }
    }
  }

  button.addEventListener('click', async () => {
    if (session) {
      const state = session;
      try {
        if (state.paused) {
          await context.resume();
          state.paused = false;
        } else {
          await context.suspend();
          state.paused = true;
        }
        if (session === state) {
          setButton(state.paused ? 'Resume' : 'Pause');
        }
      } catch {
        finish(state, true);
      }
      return;
    }

    const state = { sources: new Set(), buffers: [], bufferedSeconds: 0, nextAt: 0 };
    session = state;
    showLoading(ENGINE_PREPARATION + '…');
    try {
      context ??= new AudioContext();
      await context.resume(); // Must be requested from the button gesture.
      const paragraphs = collectParagraphs(player);
      if (!paragraphs.length) throw new Error('Article text not found');
      if (!worker) {
        worker = new Worker(new URL('./anneal-listen-worker.mjs', import.meta.url), { type: 'module' });
        worker.onmessage = receive;
        worker.onerror = () => { if (session) finish(session, true); };
        worker.onmessageerror = worker.onerror;
      }
      worker.postMessage({ type: 'start', paragraphs });
    } catch {
      finish(state, true);
    }
  });
}
