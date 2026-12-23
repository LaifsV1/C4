# The 20-counter modulo jump prototype

This is the earlier Python experiment with [modulo jumps](modulo_jumps.md).
The [Lean compiler](../lean/Guards/VirtualResults.lean) uses two counters
and has a separate correctness proof. It does not depend on this prototype.
Here L is the program length, addresses start at 0 and `@` jumps to the
current counter modulo L.

## A zero test with two adjacent destinations

Represent x by xL. Decrement once, increment a times, then execute `@`,
where 0 < a < L.

| Original x | Value at the jump | Address |
|---|---|---|
| 0 | a | a |
| Positive | xL + a − 1 | a − 1 |

Put `>>@` at address a − 1. The positive case turns twice, the zero
case once. The two cells following the data counter hold the addresses
of the zero and positive handlers. This gives a conditional branch with
no conditional instruction. Subtracting the landing address from the
data counter restores xL in both cases.

For example, with L = 100 and a = 7, the encoded values 0, 100 and 200
become 7, 106 and 206. The last two reach the same instruction and
retain distinct values.

## The compiler

[`tools/modulo_jump.py`](../tools/modulo_jump.py) compiles the same
two-register [Minsky instructions](../lean/Guards/MixedLoops.lean) used
in the fixed-jump proofs. Increment has one successor. Decrement takes
the positive successor after subtracting one, or the zero successor
without changing the register. A missing instruction halts. Both
machines start at instruction zero with all counters zero. Any fixed
source input can be supplied by prepending increments and relocating
the original instructions and targets.

For n > 0 source instructions choose M = 220 + 3n blocks of width
W = 200M. Thus L = MW. An empty source emits the empty string.
Instruction i starts at block 16 + 3i. Its next two blocks are available
for the two branches. The final block contains only increments and
implements a halt. All missing source targets go there.

At a source instruction boundary the pointer selects R, and the ring
satisfies the following invariant.

| Physical cells | Contents |
|---|---|
| 0, 10 | Scratch used during startup |
| 19 (R) | A multiple of W congruent to the current block address modulo L |
| 1 (T), 2 | Routing timer at its base and its handler address |
| 3, 11 | Source register values multiplied by L |
| 4–5, 12–13 | Addresses of the zero and positive handlers |
| 6–7, 14–15 | Increment timer at its base and its handler address |
| 8–9, 16–17 | Decrement timer at its base and its handler address |
| 18 | Unused |

All turns to a known cell take at most 19 commands. The following
operations use only literal runs of the four commands.

### Repeating an operation

A timer with base b and count c contains b + 21c. It starts at its
base. Adding 21c then jumping starts the following loop.

* For counts 1 through M the table entry at b + 21c is `>@`. It
  selects the adjacent constant and jumps to a shared handler.
* The handler turns to its operand, adds or subtracts W, turns back
  to the timer, subtracts 21 and jumps. The count has fallen by one.
* At b the table turns to a continuation counter and jumps. Data
  timers return to T. The routing timer T returns to R.

Induction on c gives exactly c operations, restores the timer and
preserves the constants. In particular M repetitions change a data
counter by exactly L. Subtraction is used only after a positive test.

To reach block q from block u, set T's count to the positive cyclic
distance from u to q, using M for a self jump. Its handler adds W to R
each time. The resulting R modulo L is qW, even after many wraps.

### Simulating one instruction

* **Increment.** Prepare T for the successor. Start the selected data
  increment timer at M. It adds L and returns to T, which dispatches
  to the successor.
* **Decrement.** Prepare T for a distance of one. Use the adjacent
  destinations described above. Both handlers restore xL. The positive
  handler starts the decrement timer at M, so the register loses L
  before T dispatches to the first branch block. The zero handler adds
  21 to T and jumps through T, selecting the second branch block.
  Each branch block prepares T for its own successor and jumps through it.

In either case all timers return to their bases. R selects the next
source block or the halt block. Every internal loop has a finite
count, so no additional divergence is possible. Conversely, an
infinite source computation takes at least one target instruction per
source step and never enters the halt block.

### Starting from zeros

The program has to build its own addresses. Let N = 120 + 12n and
A = W/4. The prefix consists of the following runs, in order.

```text
> repeated 20N − 10 times
+ repeated A times
> repeated 10 times
+ repeated 20 times
@
```

Starting at address 20j for 0 ≤ j < N with the pointer at cell 0,
the remaining turns first select cell 10, then cell 0. The pass adds
A to cell 10 and 20 to cell 0, jumping to 20(j + 1). After N passes,
address 20N skips the first ten increments of the A-run. This time
the remaining increments affect cell 0. The ten turns select cell 10
and the final increments bring it to NA + 20 = (30 + 3n)W + 20.
This is the initializer address.

The initializer visits cells 11 through 19 and 0 through 9, adding the
specified constants, timer bases and initial R value to the fresh
cells. It leaves the scratch values alone and turns to R to start
instruction zero.

### Why the pieces fit

* The prefix and both three-command branch entries occupy
  20N + W/4 + 27 positions, less than 0.66W. Thus both values of a
  fit comfortably in a source block.
* The five timer tables start at W + 21(M + 1)j for j from 0 to 4.
  Each entry fits in 21 positions. All five tables fit in block 1.
* The five arithmetic handlers start in blocks 2, 4, 6, 8 and 10.
  Each needs at most W + 60 positions. The branch handler pairs start
  in blocks 12 and 14. Each pair takes at most 2a + 21M + 100
  positions, below 2W.
* Each source block uses at most 0.66W + 42M + 100 positions,
  below W. All source blocks end before the initializer.
* The initializer writes five bases below 2W, nine handler addresses
  below 16W and the initial 16W, plus at most 30 turns and a jump.
  It fits in the remaining 189W − 20 positions before the halt block.

The emitter checks for overlapping pieces. Padding consists of
increments. Every reachable routine ends in a jump except for the
final halt block. Together with the boundary invariant this gives a
halting reduction from two-register Minsky machines. The external
undecidability result is the same one used for [fixed jumps](goto.md).

## Checks and limits

Run `lake build Guards` in `lean/` for the
[Lean arithmetic proofs](../lean/Guards/Modulo.lean). `Modulo.One.decideHalt_spec`
proves the decider correct. `Modulo.branch`, `Modulo.stride` and
`Modulo.route` check the test, register scaling and cyclic routing
arithmetic respectively.

Run `python3 tools/test_modulo_jump.py` from the repository root for
[differential tests](../tools/test_modulo_jump.py). They compare the
generated program against source execution at instruction boundaries.
The compiler trades size for a simple layout. A six-instruction source
already produces 11,328,800 commands. Its four-command output is meant
for this variant only.
