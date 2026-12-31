import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const post = readFileSync('source/_posts/lean-tetris.md', 'utf8')
const blocks = [...post.matchAll(/{% vimhl lean true %}\n([\s\S]*?)\n{% endvimhl %}/g)]
const module = new WebAssembly.Module(readFileSync('source/js/tetris.wasm'))
assert.deepEqual(WebAssembly.Module.imports(module), [])
const [source] = WebAssembly.Module.customSections(module, 'Tetris.lean')
assert.equal(Buffer.from(source).toString(), blocks.map(m => m[1]).join('\n\n') + '\n')

const game = new WebAssembly.Instance(module).exports
// Reproduce the two-row example and check the new pair.
let state = game.spawn(0x1222n, 0n, 0n)
for (const key of [2n, 2n, 4n]) state = game.step(state, key, 0n)
assert.equal(game.score(state), 4n)
assert.equal(game.delay(state), 640n)
for (let i = 0n; i < 5n; i++) assert.equal(game.cell(state, i, 0n), 0n)
assert.equal(game.cell(state, 2n, 10n), 2n)
state = game.step(state, 3n, 0n)
assert.equal(game.cell(state, 1n, 10n), 2n)

// Five identical pairs block the entry. Further events must preserve the state.
state = game.spawn(0n, 0n, 0n)
for (let i = 0; i < 5; i++) {
  assert.equal(game.ended(state), 0n)
  state = game.step(state, 4n, 0n)
}
assert.equal(game.ended(state), 1n)
assert.equal(game.step(state, 4n, 1n), state)
