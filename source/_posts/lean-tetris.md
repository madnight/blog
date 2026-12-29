---
title: Tetris
date: 2026-12-29
tags: ["lean", "functional programming"]
subtitle: Compiling a Lean 4 Game to WebAssembly
categories:
  - Computer Science
---

What is the smallest honest representation of Tetris? The usual answer spends one bit per cell, because a tetromino can come to rest above a cavity. Once overhangs exist, the height of a column says almost nothing about its contents, and the well needs a full bitmap. Give up that one possibility and the entire well collapses into five digits.

This Tetris keeps the well, the falling piece, the line clear and the quadratic bonus for clearing several rows at once. It gives up rotation and overhangs. A piece is a pair of adjacent stacks holding three cells between them. The pair slides and falls as one, but as soon as one stack touches the pile, the other drops the remaining distance into its own column. No cavity can form. Filling all five columns drains a row, draining two at once earns four points, and the game ends when the next pair no longer fits in the middle.

<div id="tetris" style="text-align:center">
<canvas width="300" height="528" style="width:min(100%,240px);display:block;margin:auto" aria-label="Tetris game board"></canvas>
<output aria-live="polite">Loading WebAssembly…</output>
<div><button id="play">Start</button> <button id="reset">Reset</button></div>
<div><button data-key="ArrowLeft" aria-label="Left">←</button> <button data-key="ArrowUp">Swap</button> <button data-key="Space">Drop</button> <button data-key="ArrowRight" aria-label="Right">→</button></div>
<a id="listing" download="Tetris.lean">View source</a> · <a href="/js/tetris.wasm">WebAssembly</a> · <a href="/js/tetris.mjs">Browser code</a>
</div>
<script type="module" src="/js/tetris.mjs"></script>

Use the buttons or the left and right arrow keys. Up exchanges the stacks, down advances one step and the space bar drops the pair. Pause before scrolling away.

[Edit, compile and run the game](/js/tetris/) in a separate tab. Try changing `n * n` to `10 * n` in `land`. A double clear should now earn 20 points. The editor downloads about 73 MB on the first build and can use several gigabytes of memory. A desktop browser is recommended.

## From Lean to the Browser

Everything below this paragraph is the game. The five code boxes are not an illustration of the implementation; they are its only source. The build script reads this article, concatenates the boxes in the order they appear and compiles the result. Editing a box and rebuilding changes what you just played.

The whole game is one unsigned 64-bit integer and one pure function over it. Pressing Drop sends an event code alongside that integer and a random seed to a WebAssembly function compiled from the `step` definition below, and receives the entire next state back. There is no object graph, no mutable board and no game loop in Lean. JavaScript owns only the timer, the keyboard and the canvas; it asks Lean for the color of every cell it paints. Even the question of which cells to paint orange is answered by [Lean 4](/lean-4/).

The [build script](https://github.com/madnight/blog/blob/master/ci/build-tetris.py) runs `lean -c` on the concatenated boxes and compiles the resulting C with the Clang and linker included in the Lean 4.10.0 Linux release. All exported functions take and return unboxed integers. This keeps the game independent of the Lean heap and garbage collector. The resulting module imports nothing at all, and the file is about three kilobytes with its own Lean source embedded alongside the code.

View source reads the compiler input from a custom section of the running WebAssembly module. To reproduce the binary, run `python3 ci/build-tetris.py` at the repository root with that Lean release on the path and compare `source/js/tetris.wasm` with the download.

## Compiling a Change Locally

The editor opens the same source file and immediately offers the prebuilt game. You can play while a new version compiles. If a round is in progress, Start new build switches to the edited game. Play last build restores the most recent successful compilation in the same tab, even after a reload.

Pressing Compile & Run starts a worker with [Lean 4 compiled to WebAssembly](https://www.npmjs.com/package/lean4-wasm). Lean checks the edited program and writes `Game.c` to an in-memory filesystem. A second worker runs [Clang and LLD](https://github.com/binji/wasm-clang) to produce `Game.wasm`. The editor exposes both files for inspection and instantiates the new module. The game in the article remains available while the editor compiles.

Two details keep the download small. First, `prelude` suppresses the implicit import of `Init`. The explicit import brings in the unsigned integer operations the game needs. The [packaging script](https://github.com/madnight/blog/blob/master/ci/stage-tetris.py) keeps the compiled `Init` library and omits the other library trees. Second, the browser decompresses the compiler binaries and library files locally.

The browser compiler is a community build of Lean 4.28.0-pre. Its output can differ from the prebuilt binary. This editor supports changes to the integer rules with the six exported signatures intact. Edits requiring heap allocation or module initialization can type-check and still fail at the linking stage.

## Five Digits

Because no cavity can form, a column is fully described by how full it is. The well is five columns wide and each column holds at most eleven cells, so four bits suffice for one height and a single hexadecimal digit per column describes the entire pile. The least significant digit represents column zero. For instance, `0x23` denotes a pile of three cells next to a pile of two, and the empty well is simply `0`.

A conventional Tetris needs one bit per cell and a rotation state, because a piece can bridge a gap. Here a column lookup is a shift and a mask, and a line clear is a subtraction.

{% vimhl lean true %}
prelude
import Init.Data.UInt.Basic

def height (b x : UInt64) : UInt64 :=
  (b >>> (4 * x)) &&& 15

def floorAt (b x : UInt64) : UInt64 :=
  max (height b x) (height b (x + 1))

def rows (b : UInt64) : UInt64 :=
  min (min (height b 0) (height b 1))
    (min (height b 2) (min (height b 3) (height b 4)))
{% endvimhl %}

`height` selects one digit: shift it down to the bottom and mask off the rest. The two stacks travel side by side and occupy columns `x` and `x + 1`, so `floorAt` takes the higher of the two neighboring columns, which is the level at which the pair stops falling. Since the stacks then settle independently, no cavity remains and every column is filled from the floor up. A row is therefore complete exactly when every column reaches it, so the number of complete rows is just the smallest of the five heights, and `rows` folds `min` across the digits.

## Packing the State

The well is five digits, so it occupies bits 0 through 19. The falling piece needs three more fields: two bits for the horizontal position of its left column, four for its vertical position and two for the size of its left stack, which bring the total to 28. Bit 28 records that entry was blocked, which is this game's game over. Everything above holds the score. One `UInt64` therefore carries the complete game, which is what makes `step` a plain integer-to-integer function and lets the browser keep, compare or discard a state by copying a number.

{% vimhl lean true %}
def pack (b x y left pts : UInt64) : UInt64 :=
  b + (x <<< 20) + (y <<< 22) + (left <<< 26) + (pts <<< 29)

@[export score]
def score (s : UInt64) : UInt64 := s >>> 29

@[export ended]
def ended (s : UInt64) : UInt64 := (s >>> 28) &&& 1

@[export spawn]
def spawn (b pts seed : UInt64) : UInt64 :=
  let blocked : UInt64 := if floorAt b 1 > 9 then 0x10000000 else 0
  pack b 1 9 (1 + seed % 2) pts + blocked
{% endvimhl %}

`pack` writes the fields back by shifting each into place, and since the fields never overlap, addition acts as a bitwise or. `score` and `ended` read their fields straight out of the top bits.

`spawn` introduces the next piece in the middle. The two stacks always contain three cells between them, so the piece is either one cell over two or two over one; the low bit of the random seed decides which side gets the extra cell, and that single bit is the game's only source of randomness. The bottom of the piece starts at height 9, leaving room above for the taller stack. If the pile under the entry columns has already grown past 9 the new piece would overlap it, so `spawn` sets bit 28 and the game is over.

## Splitting and Draining

Landing is where the representation pays off. Each stack simply adds its own size to its own column, and the piece's final vertical coordinate never enters the calculation: a stack of two always raises its column by two, no matter how far it fell. `pair` packs the two stack sizes into two adjacent digits, and one shift moves them to column `x`.

{% vimhl lean true %}
def land (b x left pts seed : UInt64) : UInt64 :=
  let pair := left + 16 * (3 - left)
  let filled := b + (pair <<< (4 * x))
  let n := rows filled
  spawn (filled - 0x11111 * n) (pts + n * n) seed
{% endvimhl %}

Clearing lines is then a single subtraction. If `n` rows are complete, every column loses exactly `n`, and subtracting `0x11111 * n` decrements all five digits at once. No digit can underflow, because `n` is by definition the smallest of them. The score grows by `n * n`, so a double clear is worth four times a single one, which is the quadratic bonus of the original game.

For example, `0x01222` has heights 2, 2, 2, 1, 0. Dropping the short stack into column 3 and the tall one into column 4 produces `0x22222`. Subtracting `0x11111` twice empties the well and earns four points. `land` finishes by calling `spawn`, so landing, clearing and the arrival of the next piece are one expression.

## One Event

A single entry point handles the clock and every key. A tick and the down arrow both send 0, left and right send 1 and 2, swap sends 3 and drop sends 4. `step` unpacks the five fields, dispatches on the event and packs a new state. Note that unsigned subtraction wraps around instead of going negative, so the left boundary needs the explicit `if x = 0` check that `min` already provides on the right.

{% vimhl lean true %}
@[export step]
def step (s key seed : UInt64) : UInt64 :=
  let b := s &&& 0xfffff
  let x := (s >>> 20) &&& 3
  let y := (s >>> 22) &&& 15
  let left := (s >>> 26) &&& 3
  let pts := score s
  if ended s = 1 then s
  else if key = 3 then pack b x y (3 - left) pts
  else if key = 1 || key = 2 then
    let dest := if key = 1 then (if x = 0 then 0 else x - 1)
                else min 3 (x + 1)
    if floorAt b dest ≤ y then pack b dest y left pts else s
  else if key = 4 || y = floorAt b x then land b x left pts seed
  else pack b x (y - 1) left pts
{% endvimhl %}

The branches read in order of precedence. A finished game is absorbing: it returns its own state for every event, so a late key or tick cannot revive or corrupt a finished round. Swapping exchanges the two stack sizes in place and replaces rotation. A sideways move succeeds only if both destination columns fit beneath the pair, otherwise the state is returned untouched and the move is silently refused. Otherwise the piece falls by one, unless it already rests on the floor, in which case the tick commits it through `land`.

Drop is the same commit taken early. It can skip every intermediate tick because `land` never looks at the vertical coordinate, so falling the remaining distance cannot change the outcome.

## Drawing a Frame

Lean also decides what the well looks like. For each of the 55 cells the canvas asks for a color index: zero denotes the background, one the settled pile and two the falling piece. A cell belongs to the pile when its row is below that column's height, and to the piece when the column is one of the two occupied and the row falls inside that stack. There is no frame buffer anywhere, in Lean or in JavaScript; the picture is recomputed from the integer on every repaint. The browser also asks how many milliseconds to wait before the next tick.

{% vimhl lean true %}
@[export cell]
def cell (s i j : UInt64) : UInt64 :=
  let x := (s >>> 20) &&& 3
  let y := (s >>> 22) &&& 15
  let left := (s >>> 26) &&& 3
  let size := if i = x then left else if i = x + 1 then 3 - left else 0
  if j < height s i then 1
  else if ended s = 0 && y ≤ j && j < y + size then 2
  else 0

@[export delay]
def delay (s : UInt64) : UInt64 :=
  700 - min 560 (15 * score s)
{% endvimhl %}

The interval decreases by 15 milliseconds per point until it reaches 140 milliseconds, which is how the game speeds up as you score. Capping the reduction before the subtraction matters: on unsigned integers, subtracting too much would wrap the interval around to an enormous value and stall the game instead of ending it.

That is the complete game. Six exported functions, one integer of state and no allocation, which is why the module needs neither the Lean runtime nor its garbage collector, and why the same source compiles unchanged in your browser.
