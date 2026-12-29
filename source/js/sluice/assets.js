async function bytes(name) {
  const response = await fetch(name)
  if (!response.ok) throw Error(name + ' returned HTTP ' + response.status)
  return response.arrayBuffer()
}

async function unpack(name) {
  const data = await bytes('tools/' + name + '.gz')
  const stream = new Blob([data]).stream().pipeThrough(new DecompressionStream('gzip'))
  return new Response(stream).arrayBuffer()
}
