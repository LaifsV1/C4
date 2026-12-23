# Jumps instead of loops

How many counters does a program need if it can jump to any instruction?
With two counters, the answer depends on which way the test goes. A jump
on zero always lands with one counter known to be zero. A jump on nonzero
can carry two independent numbers to its destination.

Keep `+`, `-` and `>` on a nonempty finite ring of natural numbers.
Decrement stops at zero. Replace both brackets with one of the following
instructions, chosen once for the whole program. There is no I/O.

| Instruction | When to go to address q | 1 counter | 2 counters | 3 counters |
|---|---|---|---|---|
| `GOTO q` | Always | Decidable | Decidable | Decidable |
| `JZ q` | Current counter is zero | Decidable | Decidable | Universal |
| `JNZ q` | Current counter is nonzero | Decidable | Universal | Universal |

We write `@n` for a jump to instruction n in whichever variant we are
studying. Each occurrence has its own fixed address, counting from zero.
For an address supplied by a counter, see [computed jumps](computed_jumps.md). A failed
test continues at the next instruction. A jump changes neither the pointer
nor the counters. Execution ends when the address is outside the program.
These are variants studied in Lean. The C4 interpreter is unchanged.

Two results hold for **any** finite ring. Halting is decidable for any
number of unconditional jumps. It is also decidable if a conditional jump
occurs at most once in the program, even though execution may visit that
instruction infinitely often.

## What counts as a step?

[`Finishes`](../lean/Guards/GotoSemantics.lean) gives rules for individual
instructions. The proofs also use [`scan`](../lean/Guards/Goto.lean), which
executes up to and including the next taken jump. A scan that runs off
the end halts. Each scan takes at most the length of the program, since
every failed test advances to the next instruction. `Jump.halts_iff`
proves the two definitions of halting equivalent.

## One jump in the program

If the target lies past the jump, the program halts. Otherwise each trip
back to the jump executes the same sequence of increments, decrements
and turns. A failed test ends the repetition.

For `JNZ`, increasing any starting values preserves a successful trip.
Each operation preserves componentwise order, and a positive test stays
positive. By Dickson's lemma, an infinite sequence of fixed-length counter
vectors contains an earlier vector bounded componentwise by a later one.
At the same address this pair proves that the intervening trips can be
repeated forever. The same argument works with any number of unconditional
jumps, since there are only finitely many addresses.

For `JZ`, increasing a value can spoil the test. Instead, suppose there
are k counters and each trip makes r turns. After k trips the pointer
has moved kr places and is back on the same counter. Operations on that
counter depend only on its own starting value. If the first test and
the next k tests all see zero, the transformation over k trips takes
zero to zero. Applying this argument at successive tests proves every
later test succeeds. [`GotoOne.lean`](../lean/Guards/GotoOne.lean) proves
this bound even when the other counters grow without limit.

## Why two counters suffice for a halting decider with JZ

Write the current counter first. Immediately after every taken `JZ`,
the state has the form `(address, 0, y)`. On one counter only the address
can vary, so waiting for termination or an exact repeat suffices.

On two counters y can grow forever. For example, `> + > JZ 0` from
`(0, 0)` returns to address 0 with `(0, 1)`, then `(0, 2)`, and so on.
Waiting for an exact repeat would miss this case.

Let L be the program length. If y exceeds L, that counter stays positive
throughout the next scan. Replacing y by a larger number preserves every
test in the scan. The other counter starts at zero and undergoes exactly
the same changes in both runs. Turns move the pointer in both runs alike.

The [decider](../lean/Guards/GotoDecide.lean) looks for termination, an
exact repeat, or a return to the same address with a larger y such that
every scan in between started with y greater than L. In the last case
the whole segment can run again indefinitely. Only finitely many states
have y at most L. An infinite run without a repeat eventually leaves
them all behind, and Dickson's lemma gives the required pair in the
remaining run. [`GotoSearch.lean`](../lean/Guards/GotoSearch.lean) proves
the search terminates. The same argument applies to `JNZ` on one counter,
where the sole value plays the role of y.

Compare [Dudenhefner's two-counter machines](related_work.md). Here a
program can decrement and test in separate instructions.

## How to jump unconditionally using a conditional jump

The [compiler](../lean/Guards/GotoCompile.lean) simulates the same
[two-counter Minsky machine](loop_guards.md#compiling-a-minsky-machine)
as the loop proofs. Each source instruction gets nine slots so a target
address can be computed directly. Short blocks jump over their padding.

With `JNZ`, store `(x + 1, y)` at block boundaries. A jump on the first
counter always succeeds. To test x, decrement once to expose x itself.
The zero branch increments back to one. The positive branch performs
the source decrement and restores the offset. Both branches can now
jump to their successors. On three counters the compiler skips over
the unused third counter when returning to the first.

With `JZ`, store `(0, x, y)`. The first counter stays zero. After testing
or updating either data counter, turn back to the first counter and
use `JZ` to reach the next block.

A prefix builds the starting values from an all-zero ring. Each source
step then takes one or two taken jumps. A source address outside the
program maps past the compiled blocks. `Jump.universal` proves that the
compiled program halts if and only if the source machine halts. As in
the loop proofs, universality and undecidability of the source model
are the external Minsky result.

## Checking the proofs

Run `lake build Guards` in `lean/`. The
[public theorems](../lean/Guards/GotoResults.lean) use the individual
instruction rules. Each decider returns true exactly for halting programs
and accepts arbitrary initial counter values.

| Case | Lean theorem |
|---|---|
| Unconditional jumps | `Jump.always_spec` |
| At most one conditional jump | `Jump.oneZ_spec`, `Jump.oneNZ_spec` |
| One counter | `Jump.z1_spec`, `Jump.nz1_spec` |
| Two counters with JZ | `Jump.z2_spec` |
| Two or three counters with JNZ, three with JZ | `Jump.universal` |
