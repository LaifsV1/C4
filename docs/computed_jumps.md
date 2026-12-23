# Computed jumps

Suppose we replace both brackets with a single command `@`. It jumps to
the instruction whose index is the current counter value, counting from
zero. It leaves the counters and pointer alone. Execution stops at any
address outside the program, including a fall off the end. The other
commands are `+`, `-` (saturating at zero) and `>` on a nonempty finite
ring. There is no I/O. This is a research variant of C4.

Unlike a [fixed jump](goto.md), `@` needs no operand. One occurrence can
reach many different instructions. Yet **halting is decidable for every
finite number of counters**. Even the largest possible running time of
a halting program of a given length on a given ring is bounded independently
of its input.

## Using the program as a table of states

Start `+-+>-->+@` on two zero counters.

```text
0 1 2 3 4 5 6 7 8
+ - + > - - > + @
```

The table shows the state immediately after each jump, with the current
counter first.

| Steps | Next instruction | Counters |
|---|---|---|
| 9 | 2 | (2, 0) |
| 16 | 4 | (4, 0) |
| 21 | 1 | (1, 2) |
| 29 | 2 | (2, 0) |

The same `@` selects three different entry points. At address 4 the
program runs `-->+@`. The two decrements take 4 down to 2, then `>`
selects the other counter and `+` takes it from 0 to 1. So the next
instruction is at address 1. The cycle repeats, with the physical
counters exchanging roles each time around.

The program is a read-only table. The counters can change without
changing the sequence of instructions. For instance, on two zero counters
`>+>@` increments the second counter forever and always jumps to 0.
Waiting for the whole machine state to repeat would miss this loop.

## Why the control flow eventually repeats

Consider two visits to the same instruction with the pointer on the
same physical counter. Look at the counters used as jump addresses
between the visits. If each of those counters has the same value at both
visits, the segment repeats forever. The other counters cannot affect
which instructions execute. Each arithmetic operation changes only the
selected counter, and only `@` can choose a successor based on its value.

Why must such a pair occur? Let L be the program length and k the ring
size. Consider a stretch of execution in which every instruction,
including the one reached at the end, is in range. Let B(m) bound the
number of steps such a stretch can last without a repeating segment
when at most m distinct counters supply jump addresses.

* With no address reads there are only Lk instruction and pointer pairs.
  We can take B(0) = Lk.
* Suppose B(m) = d. In a stretch with m + 1 possible address counters
  and no repeating segment, every window of d + 1 steps must use all
  m + 1 of them. Missing even one would give a longer stretch than
  B(m) permits.
* At the start of each such window, every one of those counters is
  below L + d. It must supply an address below L within the next d + 1
  instructions, and it can drop by at most one per preceding instruction.
* There are at most Lk(L + d)^(m + 1) choices for the instruction,
  pointer and those counter values. Any more window starts force a
  repeat. Allow d extra steps at the end for the incomplete windows.

Thus the following bound suffices.

```text
B(0)     = Lk
B(m + 1) = B(m) + Lk (L + B(m))^(m + 1)
cutoff   = B(k) + 1
```

If the machine is still executing at the cutoff, its control flow is
already periodic. For fixed k the cutoff is polynomial in L. This is
a coarse upper bound on machine steps. The Lean decider checks for
repeating segments along the way so it can stop early.

## Lean proofs

Run `lake build Guards` in `lean/`. The proofs in
[`Guards/Indirect.lean`](../lean/Guards/Indirect.lean) work for every
initial instruction, pointer and assignment of natural numbers to the
counters. [`Guards.lean`](../lean/Guards.lean) checks the example above
and prints the axioms.

| Theorem | Result |
|---|---|
| `Indirect.periodic` | A repeating segment forces the same instruction and pointer sequence forever. |
| `Indirect.cycle_of_live` | A run still in range at the cutoff has a repeating segment. |
| `Indirect.time_bound` | A run halts if and only if it has halted by the cutoff. |
| `Indirect.decideHalt_spec` | The executable decider returns true exactly for halting runs. |
