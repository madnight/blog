const AudioContext = window.AudioContext || window.webkitAudioContext;

async function initialize() {
  const player = document.querySelector('[data-anneal-listen]');
  if (!player || !/^\/google-anneal\/?$/.test(location.pathname) || !AudioContext || !window.Worker) return;
  let adapter;
  try {
    adapter = await navigator.gpu?.requestAdapter();
  } catch {
    // An exposed WebGPU API does not guarantee a usable adapter.
    return;
  }
  if (adapter?.features.has('shader-f16')) mount(player);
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
    if (session !== state || state.pending || state.done || state.sources.size >= 2) return;
    state.pending = true;
    worker.postMessage({ type: 'pull' });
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
        status.textContent = 'Downloading voice: ' + percent + '%';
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
        if (!state.sources.size) finish(state);
        break;
      case 'audio': {
        state.pending = false;
        try {
          const buffer = context.createBuffer(1, data.samples.length, data.sampleRate);
          buffer.copyToChannel(data.samples, 0);
          const source = context.createBufferSource();
          source.buffer = buffer;
          source.connect(context.destination);
          const at = Math.max(context.currentTime + 0.02, state.nextAt);
          state.nextAt = at + buffer.duration;
          state.sources.add(source);
          source.onended = () => {
            source.disconnect();
            state.sources.delete(source);
            if (state.done && !state.sources.size) finish(state);
            else pull(state);
          };
          source.start(at);
          if (!state.playing) {
            state.playing = true;
            progress.hidden = true;
            status.textContent = 'Playing';
            setButton('Pause');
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
          status.textContent = state.paused ? 'Paused' : 'Playing';
          setButton(state.paused ? 'Resume' : 'Pause');
        }
      } catch {
        finish(state, true);
      }
      return;
    }

    const state = { sources: new Set(), nextAt: 0 };
    session = state;
    showLoading('Loading voice…');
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
