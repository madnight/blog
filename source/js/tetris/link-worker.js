importScripts('assets.js', 'tools/shared.js')

async function link(data) {
  let log = ''
  const api = new API({
    compileStreaming: async name => WebAssembly.compile(await unpack(name)),
    readBuffer: unpack,
    hostWrite: text => { log += text }
  })
  await api.ready
  api.memfs.addDirectory('include/lean')
  api.memfs.addFile('include/lean/lean.h', await bytes('tools/lean.h'))
  api.memfs.addFile('include/lean/config.h', await bytes('config.h'))
  api.memfs.addFile('include/stdatomic.h', await bytes('tools/stdatomic.h'))
  api.memfs.addFile('Game.c', data)
  try {
    await api.run(await api.getModule('clang'), 'clang', '-cc1', '-emit-obj',
      '-ffreestanding', '-internal-isystem', '/lib/clang/8.0.1/include',
      '-internal-isystem', '/include', '-DNDEBUG', '-O2', '-o', 'game.o', '-x', 'c', 'Game.c')
    postMessage({status: 'Linking WebAssembly…'})
    const exports = ['cell', 'step', 'score', 'delay', 'ended', 'spawn']
    // Unused boxed wrappers reference the Lean runtime. Discard these and
    // reject any remaining imports before sending the module to the page.
    await api.run(await api.getModule('lld'), 'wasm-ld', '--no-threads', '--no-entry',
      '--allow-undefined', '--gc-sections', ...exports.map(name => '--export=' + name),
      'game.o', '-o', 'game.wasm')
  } catch (error) {
    throw Error(error.message + '\n' + log.slice(-3000))
  }
  const wasm = api.memfs.getFileContents('game.wasm').slice()
  const module = await WebAssembly.compile(wasm)
  if (WebAssembly.Module.imports(module).length) throw Error('This edit needs the Lean runtime.')
  postMessage({data: wasm}, [wasm.buffer])
}

onmessage = event => link(event.data).catch(error => postMessage({error: String(error)}))
