# How deep do C4 loops have to be?

With three or four counters, **depth 2 is enough and depth 1 is decidable**.
The number of loops in the program can grow with the machine being simulated.
Their nesting depth stays fixed.

We use balanced programs without I/O and natural-number counters. Decrement
stops at zero. The first cell in a list is the current one and `>` rotates
the list to the left. Both brackets test whichever cell is current at the
time. Depth is the maximum number of enclosing control constructs, so
`[-][>]` has depth 1 and `[[-]>]` has depth 2.

| Counters | No loops | Depth ≤ 1 | Depth ≤ 2 | Any depth |
|---|---|---|---|---|
| 1 or 2 | Always halts | Decidable | Decidable | Decidable |
| 3 or 4 | Always halts | Decidable | Universal | Universal |

The [two-counter decider](two_counter_decidability.md) covers arbitrary
nesting. For one counter, erase all moves and leave the second counter
unused. The depth-1 argument below works for every finite nonempty ring.

## Depth 1

Take a loop with a straight-line body. Record the counters at each test,
starting with the current one. Stop when either of two things happens.

1. The first counter is zero. The loop exits with this list of counters.
2. Every counter is at least as large as at some single earlier test.
   The loop runs forever.

For example, `[>+]` from (1, 0) reaches (1, 1) and then (2, 1).
The second test already proves divergence. Waiting for an exact repeat
would never work here.

Why is the second rule sound? Increment, saturating decrement and rotation
all preserve componentwise order. So if test j dominates test i, the next
j − i tests dominate the corresponding tests of the previous block.
All their first counters stay positive. The argument repeats indefinitely.

Why does the search stop? Dickson's lemma gives a comparable pair in any
infinite sequence of lists of naturals of the same length. In
[Flat.lean](../lean/Guards/Flat.lean), `dickson` takes an infinite
nondecreasing subsequence in the first coordinate and applies induction
to the remaining coordinates. `solveSpec` proves the search correct for
one loop. Sequential composition gives `Rings.evalFlat_spec` for the
whole program, from any initial values.

## Depth 2

The compiler in [Depth.lean](../lean/Guards/Depth.lean) has one outer
loop. One pass simulates a machine instruction or detects a halted machine.
All loops inside that pass have straight-line bodies.

For a machine of length L, put K = L + 1 and m = 6K. As in the
[guard construction](loop_guards.md), encode a configuration by

    n = K · 2^a · 3^b + min(pc, L).

Writing n = mq + r, the residue r determines the instruction and whether
each register is zero. For each continuing row the next encoding is Aq + B
with A positive. The problem is to select a row and apply its arithmetic
without putting the arithmetic loops inside a conditional.

### Getting the quotient and remainder

At the outer test the counters are (1, 0, n). On four counters there is
also a trailing 1, which stays fixed. Clear the first counter. `splitNum`
copies n into two cells, draining the source. Subtract m − 1 from one
copy and repeatedly subtract m until zero, counting the passes. Saturation
makes the count exactly q, even for n < m. Use that count to subtract mq
from the intact copy while transferring q to the cleared cell. `prepare`
arranges the result as

    (r + 1, 0, q + 1).

### Selecting a row

The compiler writes out all m updates in order. Call the three cells
selector, scratch and payload. The payload represents aq + b as aq + b + 1.
Initially a = 1 and b = 0. While the selector is positive each update
replaces this expression by the next row's cq + d + 1 and decrements the
selector. Once it reaches zero the remaining updates do nothing. For
example, r = 2 applies rows 0, 1 and 2, leaving row 2's result.

The trick is that `[>]` stops on the **first zero**. With a positive
selector it moves to scratch, so the following cell is the payload.
With a zero selector it stays put, so the following cell is scratch.
The same code can now operate on a positive payload or on zero.

- Subtract b, then repeatedly subtract a and add c to the preceding cell
  on each pass. The active case takes q + 1 passes because aq + 1 is
  positive and decrement saturates. Transfer back and subtract c − 1.
  This leaves cq + 1. In the inactive case both cells stay zero.
- Move one cell forward and scan with `[>]`. In the active case the scan
  passes the positive payload, any spacer and the selector. In the
  inactive case it starts on scratch. Both routes end on scratch, so a
  fixed number of moves returns to the selector.
- A separate loop adds the constant d to the payload and ends on scratch
  after one pass if active. Realign as above and decrement the selector.

The extra 1 keeps the payload positive during the scan, including when
q = 0. The proofs are `updateActive`, `updateIdle` and `walkRun`.

### Continuing or halting

For a continuing row use c = 2A and d = 2B + 1. For a halting row use
c = 2 and d = 0. This keeps every slope positive. Remove the payload's
extra 1 and split by 2. A continuing row yields (1, 0, Aq + B) and a
halting row yields (0, 0, q). Only the first cell controls the outer loop.

`Rings.universal` proves that the compiled program, starting with all
counters zero, halts exactly when the source Minsky machine halts on the
given input. The input is built into the initial increments.
`Rings.syntaxBound` proves that only ordinary loops occur and the depth
is exactly 2. The parameter is false for three counters and true for four.
As in the guard proof, the classical undecidability of Minsky halting
is the external step.

## Two counters with other guards

Count each `if zero` as one level too. A question mark means the proofs
here leave the case unresolved.

| Constructs allowed | Depth ≤ 1 | Depth ≤ 2 | Depth ≤ 3 | Depth ≤ 4 | Any depth |
|---|---|---|---|---|---|
| While nonzero | Decidable | Decidable | Decidable | Decidable | Decidable |
| While zero | Decidable | Decidable | Decidable | Decidable | Decidable |
| Both loops | Decidable | ? | ? | Universal | Universal |
| While nonzero and one-armed `if zero` | Decidable | ? | ? | Universal | Universal |

At depth 1 the constructs can only occur in sequence. Use the flat
decider for ordinary loops, the [while-zero decider](loop_guards.md)
for reversed loops and direct evaluation for a one-shot test.
[FlatMixed.lean](../lean/Guards/FlatMixed.lean) proves that the list and
pair semantics agree on ordinary two-counter programs and verifies this
combined evaluator in `Rings.evalMixed_spec`.

The four levels in `Mixed.depthBound` are the machine loop, the sweep
through the table, the zero test selecting a row and the transfer loop
that multiplies the quotient. Making the test one-shot still leaves the
transfer inside it. This accounts for the depth of this compiler only.

## Checking the proofs

From `lean/` with Lean 4.36.0, run

    lake build Guards
    lake env leanchecker Guards

[Guards.lean](../lean/Guards.lean) includes executable examples and
prints the axioms. Lean's kernel and nanoda independently checked the
export of the four main `Rings` results (3,706 declarations), allowing
only `propext`, `Classical.choice` and `Quot.sound`.
