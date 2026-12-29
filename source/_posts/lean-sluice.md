---
title: Sluice
date: 2026-12-29
tags: ["lean", "functional programming"]
subtitle: Interpreting a Falling-Block Game in Lean 4 on a Static Page
categories:
  - Computer Science
---

What is the smallest representation of a falling-block game? If a block can come to rest above a cavity, the height of a column tells us very little about its contents. Change one rule and the entire board fits into five digits.

In Sluice, two adjacent stacks fall together. As soon as one touches the pile, the other falls the remaining distance independently. Fill all five columns to drain a row. Draining two rows at once earns four points. The game ends when the next pair cannot enter in the middle.

<div id="sluice" style="text-align:center">
<canvas width="300" height="528" style="width:min(100%,240px);display:block;margin:auto" aria-label="Sluice game board"></canvas>
<output aria-live="polite">Loading Lean definitions…</output>
<div><button id="play">Start</button> <button id="reset">Reset</button></div>
<div><button data-key="ArrowLeft" aria-label="Left">←</button> <button data-key="ArrowUp">Swap</button> <button data-key="Space">Drop</button> <button data-key="ArrowRight" aria-label="Right">→</button></div>
<a id="listing" download="Sluice.lean">View source</a> · <a href="/js/sluice.mjs">Interpreter</a>
</div>
<script type="module" src="/js/sluice.mjs"></script>

Use the buttons or the left and right arrow keys. Up exchanges the stacks, down advances one step and the space bar drops the pair. Pause before scrolling away.

## Five Digits

The browser reads the following code boxes in order. **View source** extracts the same text into a Lean file. The small [interpreter](/js/sluice.mjs) implements just the fragment used here. It evaluates natural number expressions and function applications, leaving type checking to [Lean 4](/lean-4/) when the file is checked separately.

{% vimhl lean true %}
def height (board x : Nat) : Nat :=
  (board / (16 ^ x)) % 16

def lower (a b : Nat) : Nat :=
  if a ≤ b then a else b

def higher (a b : Nat) : Nat :=
  if a ≤ b then b else a
{% endvimhl %}

Column zero occupies the least significant hexadecimal digit. For example, 35 is twice 16 plus 3, so its first two heights are 3 and 2. A column holds at most eleven cells. Adding a legal stack can therefore never carry into the next digit.

## Contact

The two stacks have a common bottom coordinate, measured from the floor. If the underlying heights are 3 and 2, the pair stops at 3. Moving sideways is legal only if both destination columns fit beneath the current bottom.

{% vimhl lean true %}
def floorAt (board x : Nat) : Nat :=
  higher (height board x) (height board (x + 1))

def move (board x y target : Nat) : Nat :=
  if target ≤ 3 then
    if floorAt board target ≤ y then target else x
  else x

def shift (b x y direction : Nat) : Nat :=
  move b x y ((x + direction) - 1)

def descend (board x y : Nat) : Nat :=
  higher (floorAt board x) (y - 1)
{% endvimhl %}

The direction is 0 for left and 2 for right. The left stack can occupy columns 0 through 3. Lean's natural number subtraction saturates at zero, so a move to the left from column zero stays there. The same property keeps the falling pair above the floor.

## Splitting the Pair

Each pair contains three cells. Its left stack has either one or two cells. Subtracting that size from three gives the size on the right, and applying the same function again swaps them back.

{% vimhl lean true %}
def other (left : Nat) : Nat :=
  3 - left

def deposit (board x left : Nat) : Nat :=
  board + ((left + (16 * (other left))) * (16 ^ x))
{% endvimhl %}

Notice that `deposit` has no argument for the vertical position. At contact each stack adds directly to its own column. On the board 35, depositing one cell on the left and two on the right gives 68. Both heights are now 4.

## Draining Rows

Every column is solid. Consequently the shortest column counts the complete rows. In hexadecimal, 69905 is `11111`, so subtracting this number removes exactly one cell from every column whenever all five are occupied.

{% vimhl lean true %}
def rows (b : Nat) : Nat :=
  lower (lower (height b 0) (height b 1))
    (lower (height b 2) (lower (height b 3) (height b 4)))

def drain (b : Nat) : Nat :=
  b - (69905 * (rows b))

def points (b : Nat) : Nat :=
  (rows b) ^ 2
{% endvimhl %}

For example, start with heights 2, 2, 2, 1, 0. Dropping the short stack into column 3 and the tall one into column 4 empties the entire board. Try evaluating `#eval drain (deposit 4642 3 1)` at the end of the downloaded file with `lean Sluice.lean`.

## Starting the Next Pair

The bottom starts at height 9 so the taller stack can reach height 11. The two central entry columns must both be clear at height 9. The clock shortens the interval between steps by 15 milliseconds per point until it reaches 140 milliseconds.

{% vimhl lean true %}
def entry (b : Nat) : Nat :=
  if floorAt b 1 ≤ 9 then 1 else 0

def delay (score : Nat) : Nat :=
  higher 140 (700 - (15 * score))
{% endvimhl %}

JavaScript supplies the clock, keyboard events, drawing and a random choice of orientation. To see the connection between the text and the game, change 700 to 300 in the last code box with the browser's element inspector and press Reset. Reset reads the definitions again. The first pair now falls one step every 300 milliseconds.
