// Scoped to this editor directory. GitHub Pages cannot configure COOP/COEP.
self.addEventListener('activate', event => event.waitUntil(self.clients.claim()))
self.addEventListener('fetch', event => {
  const {request} = event
  if (!['document', 'worker'].includes(request.destination)) return
  event.respondWith((async () => {
    const response = await fetch(request)
    const headers = new Headers(response.headers)
    headers.set('Cross-Origin-Opener-Policy', 'same-origin')
    headers.set('Cross-Origin-Embedder-Policy', 'require-corp')
    return new Response(response.body, {status: response.status, headers})
  })())
})
