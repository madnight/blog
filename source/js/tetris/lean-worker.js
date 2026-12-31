importScripts('assets.js')

function installLibrary(FS, archive) {
  const view = new DataView(archive)
  const decoder = new TextDecoder()
  let offset = 0
  function field() {
    const length = view.getUint32(offset, true)
    offset += 4
    const data = new Uint8Array(archive, offset, length)
    offset += length
    return data
  }
  while (offset < archive.byteLength) {
    const name = '/lib/' + decoder.decode(field())
    FS.mkdirTree(name.slice(0, name.lastIndexOf('/')))
    FS.writeFile(name, field())
  }
}

async function compile(source) {
  const [js, wasm, library] = await Promise.all(['lean.js', 'lean.wasm', 'init'].map(unpack))
  postMessage({status: 'Starting Lean 4…'})
  const url = URL.createObjectURL(new Blob([js], {type: 'text/javascript'}))
  let diagnostics = ''
  function log(line) {
    if (!line.startsWith('[DEBUG') && !line.startsWith('  - /lib/')) diagnostics += line + '\n'
  }
  self.Module = {
    wasmBinary: new Uint8Array(wasm),
    mainScriptUrlOrBlob: url,
    noInitialRun: true,
    print: log,
    printErr: log,
    onAbort: reason => postMessage({error: String(reason)}),
    preRun: [() => {
      Module.ENV.LEAN_PATH = '/lib'
      installLibrary(Module.FS, library)
      Module.FS.mkdirTree('/workspace')
      Module.FS.writeFile('/workspace/Game.lean', source)
    }],
    onRuntimeInitialized() {
      postMessage({status: 'Checking Lean and generating C…'})
      try {
        const code = callMain(['-DElab.async=false', '-c', 'Game.c', 'Game.lean'])
        if (code) throw Error('Lean exited with status ' + code)
        const data = Module.FS.readFile('/workspace/Game.c')
        postMessage({data}, [data.buffer])
      } catch (error) {
        postMessage({error: error.message + '\n' + diagnostics.slice(-4000)})
      }
    }
  }
  importScripts(url)
}

onmessage = event => compile(event.data).catch(error => postMessage({error: String(error)}))
