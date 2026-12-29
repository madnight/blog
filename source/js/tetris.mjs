// The theme replaces document.body.innerHTML during DOMContentLoaded.
document.addEventListener('DOMContentLoaded', async () => {
  const root = document.querySelector('#tetris')
  if (!root) return
  const status = root.querySelector('output')
  try {
    const response = await fetch('/js/tetris.wasm')
    if (!response.ok) throw Error(response.statusText)
    const {module, instance} = await WebAssembly.instantiate(await response.arrayBuffer())
    const [source] = WebAssembly.Module.customSections(module, 'Tetris.lean')
    root.querySelector('#listing').href = URL.createObjectURL(new Blob([source], {type:'text/plain'}))
    mount(root, instance.exports)
  } catch (error) {
    status.textContent = 'Could not load the Lean game.'
    console.error(error)
  }
})

export function mount(root, game) {
  const ctx = root.querySelector('canvas').getContext('2d')
  const play = root.querySelector('#play')
  const status = root.querySelector('output')
  const keys = new Map([
    ['ArrowDown', 0n], ['ArrowLeft', 1n], ['ArrowRight', 2n], ['ArrowUp', 3n], ['Space', 4n]
  ])
  const seed = () => BigInt(Math.floor(Math.random() * 65536))
  let state, timer, started
  const controller = new AbortController()

  function reset() {
    clearInterval(timer)
    timer = null
    started = false
    state = game.spawn(0n, 0n, seed())
    draw()
  }

  function draw() {
    const colors = ['#1c3049', '#47caba', '#ffb657']
    ctx.fillStyle = '#101c2e'
    ctx.fillRect(0, 0, 300, 528)
    for (let i = 0; i < 5; i++) {
      for (let j = 0; j < 11; j++) {
        ctx.fillStyle = colors[game.cell(state, BigInt(i), BigInt(j))]
        ctx.beginPath()
        ctx.roundRect(32 + i*48, 484 - j*48, 44, 40, 7)
        ctx.fill()
      }
    }
    const over = game.ended(state)
    status.textContent = (over ? 'Game over · ' : '') + 'Score ' + game.score(state)
    play.textContent = over ? 'Restart' : timer ? 'Pause' : 'Start'
  }

  function schedule() {
    clearInterval(timer)
    timer = game.ended(state) ? null :
      setInterval(() => act('ArrowDown'), Number(game.delay(state)))
  }

  function act(key) {
    if (!timer) return
    const before = state
    state = game.step(state, keys.get(key), seed())
    if (game.ended(state) || game.delay(state) !== game.delay(before)) schedule()
    draw()
  }

  play.onclick = () => {
    if (game.ended(state)) reset()
    if (timer) {
      clearInterval(timer)
      timer = null
    } else {
      started = true
      schedule()
    }
    draw()
  }
  root.querySelector('#reset').onclick = reset
  root.querySelectorAll('[data-key]').forEach(button => {
    button.onclick = () => act(button.dataset.key)
  })
  root.onkeydown = event => {
    if (!timer || !keys.has(event.code)) return
    event.preventDefault()
    if (!event.repeat || event.code !== 'Space') act(event.code)
  }
  document.addEventListener('visibilitychange', () => {
    if (document.hidden && timer) play.click()
  }, {signal: controller.signal})
  reset()
  return {
    inProgress: () => started && !game.ended(state),
    dispose() {
      clearInterval(timer)
      controller.abort()
    }
  }
}
