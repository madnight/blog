import {mount} from '../tetris.mjs'

const editor = document.querySelector('textarea')
const status = document.querySelector('pre')
const compile = document.querySelector('#compile')
const cancel = document.querySelector('#cancel')
const board = document.querySelector('aside')
const artifacts = document.querySelector('#artifacts')
const previous = document.querySelector('#previous')
const version = document.querySelector('#version')
const switchGame = document.querySelector('#switch')
const cacheKey = 'tetris:last-build:v1'
let game, saved, article, activeSource

function showGame(module, source, label, start = false) {
  const {exports} = new WebAssembly.Instance(module)
  game?.dispose()
  game = mount(board, exports)
  activeSource = source
  version.textContent = label
  board.hidden = false
  if (start) {
    const play = board.querySelector('#play')
    play.focus()
    play.click()
  }
}

function showArtifacts(c, wasm) {
  artifacts.querySelectorAll('a').forEach((a, i) => {
    URL.revokeObjectURL(a.href)
    a.href = URL.createObjectURL(new Blob([i ? wasm : c]))
  })
  artifacts.hidden = false
}

function saveBuild(c, wasm) {
  // A single tab-local entry keeps edits private and bounds storage.
  saved = {article, source: editor.value, c: [...c], wasm: [...wasm]}
  try {
    sessionStorage.setItem(cacheKey, JSON.stringify(saved))
  } catch {
    // Playing the module does not depend on available storage.
  }
  previous.hidden = false
}

previous.onclick = async () => {
  const wasm = new Uint8Array(saved.wasm)
  const module = await WebAssembly.compile(wasm)
  editor.value = saved.source
  showArtifacts(new Uint8Array(saved.c), wasm)
  switchGame.hidden = true
  showGame(module, saved.source, 'Last local build', true)
  status.textContent = 'Restored the last successful build from this tab.'
}

editor.oninput = () => {
  if (!switchGame.hidden) switchGame.hidden = true
  status.textContent = editor.value === activeSource
    ? 'The board matches the editor.'
    : 'The board is running the previous source. Compile to apply your edits.'
}

async function prepare() {
  if (!crossOriginIsolated && navigator.serviceWorker && !navigator.serviceWorker.controller) {
    try {
      await navigator.serviceWorker.register('./isolate.js')
      await navigator.serviceWorker.ready
      location.reload()
      return
    } catch {
      // The prebuilt game also works without shared memory.
    }
  }
  const response = await fetch('../tetris.wasm')
  const module = await WebAssembly.compile(await response.arrayBuffer())
  const [source] = WebAssembly.Module.customSections(module, 'Tetris.lean')
  article = new TextDecoder().decode(source)
  editor.value = article
  showGame(module, article, 'Article build')
  try {
    saved = JSON.parse(sessionStorage.getItem(cacheKey))
    previous.hidden = saved?.article !== article
  } catch {
    // Session storage is optional.
  }
  compile.disabled = !crossOriginIsolated
  status.textContent = crossOriginIsolated
    ? 'Ready to play. The compiler loads only on request.'
    : 'Play is available. Compilation requires HTTPS or localhost and service workers.'
}

async function stage(script, input) {
  const worker = new Worker(script)
  try {
    return await new Promise((resolve, reject) => {
      cancel.onclick = () => reject(Error('Compilation cancelled.'))
      worker.onerror = event => reject(Error(event.message || 'Compiler worker failed.'))
      worker.onmessage = ({data}) => {
        if (data.error) reject(Error(data.error))
        else if (data.status) status.textContent = data.status
        else resolve(data.data)
      }
      worker.postMessage(input)
    })
  } finally {
    worker.terminate()
  }
}

compile.onclick = async () => {
  switchGame.hidden = previous.disabled = compile.disabled = editor.readOnly = true
  cancel.hidden = false
  status.textContent = 'Loading the Lean compiler and Init…'
  const start = performance.now()
  try {
    const c = await stage('lean-worker.js', editor.value)
    if (new TextDecoder().decode(c).includes('___closed__')) {
      throw Error('This edit needs module initialization. Use scalar expressions only.')
    }
    status.textContent = 'Compiling the generated C with Clang…'
    const wasm = await stage('link-worker.js', c)
    const module = await WebAssembly.compile(wasm)
    showArtifacts(c, wasm)
    saveBuild(c, wasm)
    status.textContent = 'Compiled locally in ' + ((performance.now() - start) / 1000).toFixed(1) + ' s.'
    const run = () => {
      switchGame.hidden = true
      showGame(module, saved.source, 'Local build', true)
    }
    // Never discard a round that the reader played during compilation.
    if (game.inProgress()) {
      switchGame.onclick = run
      switchGame.hidden = false
    } else run()
  } catch (error) {
    status.textContent = error.message
  } finally {
    cancel.hidden = true
    previous.disabled = compile.disabled = editor.readOnly = false
  }
}

prepare().catch(error => { status.textContent = error.message })
