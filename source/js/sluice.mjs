// Recursive descent for the first-order Nat fragment in the article.
// Each expression yields a function of its local bindings.
export function interpret(source) {
  const tokens = source.match(/:=|[a-zA-Z]+|[0-9]+|\S/gu) || []
  const defs = new Map()
  const precedence = { '≤': 1, '+': 2, '-': 2, '*': 3, '/': 3, '%': 3, '^': 4 }
  const ops = {
    '≤': (a,b) => a <= b, '+': (a,b) => a+b, '-': (a,b) => a>b ? a-b : 0n,
    '*': (a,b) => a*b, '/': (a,b) => b ? a/b : 0n,
    '%': (a,b) => b ? a%b : a, '^': (a,b) => a**b
  }
  let pos = 0
  function take(expected) {
    const t = tokens[pos++]
    if (!t || (expected && t !== expected)) throw Error('Expected ' + (expected || 'expression'))
    return t
  }
  function atom() {
    const t = take()
    if (t === '(') {
      const inner = expr()
      take(')')
      return inner
    }
    if (t === 'if') {
      const test = expr()
      take('then')
      const yes = expr()
      take('else')
      const no = expr()
      return env => test(env) ? yes(env) : no(env)
    }
    if (/^\d+$/.test(t)) return () => BigInt(t)
    if (defs.has(t)) {
      const {params, call} = defs.get(t)
      const args = params.map(() => atom())
      return env => call(...args.map(arg => arg(env)))
    }
    return env => {
      if (!env.has(t)) throw Error('Unknown name ' + t)
      return env.get(t)
    }
  }
  function expr(min = 1) {
    let result = atom()
    while (precedence[tokens[pos]] >= min) {
      const op = take()
      const left = result
      const right = expr(precedence[op] + (op === '^' ? 0 : 1))
      result = env => ops[op](left(env), right(env))
    }
    return result
  }
  while (pos < tokens.length) {
    take('def')
    const name = take()
    take('(')
    const params = []
    while (tokens[pos] !== ':') params.push(take())
    for (const t of [':','Nat',')',':','Nat',':=']) take(t)
    const body = expr()
    const call = (...args) => body(new Map(params.map((p,i) => [p,args[i]])))
    defs.set(name, {params, call})
  }
  return (name,...args) => defs.get(name).call(...args)
}

function mount(root) {
  const ctx = root.querySelector('canvas').getContext('2d')
  const play = root.querySelector('#play')
  const status = root.querySelector('output')
  const listing = root.querySelector('#listing')
  let run, board, x, y, left, score, over, timer

  function spawn() {
    x = 1n
    y = 9n
    left = Math.random() < 0.5 ? 1n : 2n
    over = !run('entry', board)
  }

  function reset() {
    clearInterval(timer)
    timer = null
    const source = [...root.closest('article').querySelectorAll('figure.highlight pre')].map(pre => {
      const copy = pre.cloneNode(true)
      copy.querySelectorAll('span[id^="L"]').forEach(line => line.remove())
      return copy.textContent.replaceAll('\u00a0', ' ').trim()
    }).join('\n\n') + '\n'
    URL.revokeObjectURL(listing.href)
    listing.href = URL.createObjectURL(new Blob([source], {type:'text/plain'}))
    run = interpret(source)
    board = score = 0n
    spawn()
    draw()
  }

  function draw() {
    ctx.fillStyle = '#101c2e'
    ctx.fillRect(0,0,300,528)
    function cell(i,j,color) {
      ctx.fillStyle = color
      ctx.beginPath()
      ctx.roundRect(32 + Number(i)*48, 484 - Number(j)*48, 44, 40, 7)
      ctx.fill()
    }
    for (let i=0n; i<5n; i++) {
      const h = run('height',board,i)
      for (let j=0n; j<11n; j++) cell(i,j,j<h ? '#47caba' : '#1c3049')
    }
    if (!over) {
      for (const [i,n] of [[x,left],[x+1n,run('other',left)]]) {
        for (let j=0n; j<n; j++) cell(i,y+j,'#ffb657')
      }
    }
    status.textContent = (over ? 'Game over · ' : '') + 'Score ' + score
    play.textContent = over ? 'Restart' : timer ? 'Pause' : 'Start'
  }

  function schedule() {
    clearInterval(timer)
    timer = over ? null : setInterval(() => act('ArrowDown'), Number(run('delay',score)))
  }

  function act(key) {
    if (!timer) return
    if (key === 'ArrowUp') left = run('other',left)
    else if (key === 'ArrowLeft' || key === 'ArrowRight') {
      x = run('shift',board,x,y,key === 'ArrowLeft' ? 0n : 2n)
    } else {
      const next = run('descend',board,x,y)
      if (key === 'Space' || next === y) {
        const filled = run('deposit',board,x,left)
        score += run('points',filled)
        board = run('drain',filled)
        spawn()
        schedule()
      } else y = next
    }
    draw()
  }

  play.onclick = () => {
    if (over) reset()
    if (timer) {
      clearInterval(timer)
      timer = null
    } else schedule()
    draw()
  }
  root.querySelector('#reset').onclick = reset
  root.querySelectorAll('[data-key]').forEach(button => {
    button.onclick = () => act(button.dataset.key)
  })
  root.onkeydown = event => {
    if (!timer || !['ArrowLeft','ArrowRight','ArrowDown','ArrowUp','Space'].includes(event.code)) return
    event.preventDefault()
    if (!event.repeat || event.code !== 'Space') act(event.code)
  }
  document.addEventListener('visibilitychange', () => {
    if (document.hidden && timer) play.click()
  })
  reset()
}

// The theme replaces document.body.innerHTML during DOMContentLoaded.
if (typeof document !== 'undefined') {
  document.addEventListener('DOMContentLoaded', () => mount(document.querySelector('#sluice')))
}
