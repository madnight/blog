import {mount} from '../sluice.mjs'

const editor = document.querySelector('textarea')
const status = document.querySelector('pre')
const compile = document.querySelector('#compile')
const cancel = document.querySelector('#cancel')
const board = document.querySelector('aside')
const artifacts = document.querySelector('#artifacts')
let dispose

async function prepare() {
  if (!crossOriginIsolated) {
    if (!navigator.serviceWorker || navigator.serviceWorker.controller) {
      throw Error('Open this editor in a top-level HTTPS tab with service workers enabled.')
    }
    await navigator.serviceWorker.register('./isolate.js')
    await navigator.serviceWorker.ready
    location.reload()
    return
  }
  const response = await fetch('../sluice.wasm')
  const module = await WebAssembly.compile(await response.arrayBuffer())
  const [source] = WebAssembly.Module.customSections(module, 'Sluice.lean')
  editor.value = new TextDecoder().decode(source)
  compile.disabled = false
  status.textContent = 'Ready. Compilation runs on this device.'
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
  dispose?.()
  board.hidden = artifacts.hidden = compile.disabled = editor.readOnly = true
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
    const {instance} = await WebAssembly.instantiate(wasm)
    artifacts.querySelectorAll('a').forEach((a, i) => {
      URL.revokeObjectURL(a.href)
      a.href = URL.createObjectURL(new Blob([i ? wasm : c]))
    })
    dispose = mount(board, instance.exports)
    board.hidden = artifacts.hidden = false
    status.textContent = 'Compiled locally in ' + ((performance.now() - start) / 1000).toFixed(1) + ' s.'
    const play = board.querySelector('#play')
    play.focus()
    play.click()
  } catch (error) {
    status.textContent = error.message
  } finally {
    cancel.hidden = true
    compile.disabled = editor.readOnly = false
  }
}

prepare().catch(error => { status.textContent = error.message })
