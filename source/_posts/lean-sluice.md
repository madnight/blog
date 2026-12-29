---
title: Sluice
date: 2026-12-29
tags: ["lean", "functional programming"]
subtitle: Compiling a Lean 4 Game to WebAssembly
categories:
  - Computer Science
---

What is the smallest representation of a falling-block game? If a block can come to rest above a cavity, the height of a column tells us very little about its contents. Change one rule and the entire board fits into five digits.

In Sluice, two adjacent stacks fall together. As soon as one touches the pile, the other falls the remaining distance independently. Fill all five columns to drain a row. Draining two rows at once earns four points. The game ends when the next pair cannot enter in the middle.

<div id="sluice" style="text-align:center">
<canvas width="300" height="528" style="width:min(100%,240px);display:block;margin:auto" aria-label="Sluice game board"></canvas>
<output aria-live="polite">Loading WebAssembly…</output>
<div><button id="play">Start</button> <button id="reset">Reset</button></div>
<div><button data-key="ArrowLeft" aria-label="Left">←</button> <button data-key="ArrowUp">Swap</button> <button data-key="Space">Drop</button> <button data-key="ArrowRight" aria-label="Right">→</button></div>
<a id="listing" download="Sluice.lean">View source</a> · <a href="/js/sluice.wasm">WebAssembly</a> · <a href="/js/sluice.mjs">Browser code</a>
</div>
<script type="module" src="/js/sluice.mjs"></script>

Use the buttons or the left and right arrow keys. Up exchanges the stacks, down advances one step and the space bar drops the pair. Pause before scrolling away.

[Edit, compile and run the game](/js/sluice/) in a separate tab. Try changing `n * n` to `10 * n` in `land`. A double clear should now earn 20 points. The editor downloads about 73 MB on the first build and can use several gigabytes of memory. A desktop browser is recommended.

## From Lean to the Browser

Pressing Drop sends an event code alongside the state and a random seed to a WebAssembly function compiled from the `step` definition below. The function returns the entire next game state. Even the question of which cells to paint orange is answered by [Lean 4](/lean-4/).

The [build script](https://github.com/madnight/blog/blob/master/ci/build-sluice.py) concatenates the code boxes, runs `lean -c` and compiles the resulting C with the Clang and linker included in the Lean 4.10.0 Linux release. All exported functions take and return unboxed integers. This keeps the game independent of the Lean heap and garbage collector.

View source reads the compiler input from a custom section of the running WebAssembly module. To reproduce the binary, run `python3 ci/build-sluice.py` at the repository root with that Lean release on the path and compare `source/js/sluice.wasm` with the download.

## Compiling a Change Locally

The editor opens the same source file and immediately offers the prebuilt game. You can play while a new version compiles. If a round is in progress, Start new build switches to the edited game. Play last build restores the most recent successful compilation in the same tab, even after a reload.

Pressing Compile & Run starts a worker with [Lean 4 compiled to WebAssembly](https://www.npmjs.com/package/lean4-wasm). Lean checks the edited program and writes `Game.c` to an in-memory filesystem. A second worker runs [Clang and LLD](https://github.com/binji/wasm-clang) to produce `Game.wasm`. The editor exposes both files for inspection and instantiates the new module. The game in the article remains available while the editor compiles.

Two details keep the download small. First, `prelude` suppresses the implicit import of `Init`. The explicit import brings in the unsigned integer operations the game needs. The [packaging script](https://github.com/madnight/blog/blob/master/ci/stage-sluice.py) keeps the compiled `Init` library and omits the other library trees. Second, the browser decompresses the compiler binaries and library files locally.

The browser compiler is a community build of Lean 4.28.0-pre. Its output can differ from the prebuilt binary. This editor supports changes to the integer rules with the six exported signatures intact. Edits requiring heap allocation or module initialization can type-check and still fail at the linking stage.

## Five Digits

Each column holds at most eleven cells, so four bits suffice for its height. The least significant digit represents column zero. For instance, `0x23` denotes a pile of three cells next to a pile of two.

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

The two stacks travel side by side. The higher of the two columns determines where the pair stops. Since the stacks then settle independently, no cavities remain. The shortest column therefore counts the complete rows.

## Packing the State

The board occupies bits 0 through 19. Two bits for the horizontal position, four for the vertical position and two for the size of the left stack bring the total to 28. Bit 28 records a blocked entry. The remaining bits hold the score.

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

The two stacks contain three cells between them. The low bit of a random input determines which side gets the extra cell. The bottom starts at height 9, leaving room for the taller stack.

## Splitting and Draining

When the pair lands, each stack adds directly to its column. Its final vertical coordinate disappears from the calculation.

{% vimhl lean true %}
def land (b x left pts seed : UInt64) : UInt64 :=
  let pair := left + 16 * (3 - left)
  let filled := b + (pair <<< (4 * x))
  let n := rows filled
  spawn (filled - 0x11111 * n) (pts + n * n) seed
{% endvimhl %}

For example, `0x01222` has heights 2, 2, 2, 1, 0. Dropping the short stack into column 3 and the tall one into column 4 produces `0x22222`. Subtracting `0x11111` twice empties the board and earns four points.

## One Event

A clock tick and the down arrow both send 0. Left and right send 1 and 2, swap sends 3 and drop sends 4. Unsigned subtraction wraps around, so the left boundary needs an explicit check.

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

A sideways move succeeds only if both destination columns fit beneath the pair. A tick at contact commits the pair. Dropping can skip every intermediate tick because `land` depends only on the pile, the horizontal position and the stack sizes for its placement calculation.

## Drawing a Frame

The canvas asks for a color index at each coordinate. Zero denotes the background, one the settled pile and two the falling pair. The browser also asks how many milliseconds to wait before the next tick.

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

The interval decreases by 15 milliseconds per point until it reaches 140 milliseconds. Capping the reduction before subtraction prevents a high score from wrapping the interval around to a large unsigned value.
