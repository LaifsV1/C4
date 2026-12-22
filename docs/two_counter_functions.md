# What can two counters compute?

On two counters, `-[-->+>]` computes the quotient on division by 2.
No program can always return the remainder under the same conventions.
This holds for arbitrarily deep nesting.

The results here are for balanced C4 programs without I/O on two
natural-number counters. Decrement stops at zero. The [Lean definitions](../lean/counters/Counters/Spec.lean)
use a pair ordered as (current, other), so `>` swaps the two entries.

## Reading the answer

Start a fixed program at (x, a), where a is a constant. Choose in advance
whether to read the current or the other counter when the program stops.
The program computes f if it halts for every x and the chosen counter
contains f(x). This is `Counters.Computes` in
[Functions.lean](../lean/counters/Counters/Functions.lean). The answer
is a number in a counter. The definition gives no access to the run time,
the history of pointer moves or an external decoder.

| Function | Lean result |
|---|---|
| 2x | `doubleComputes`, using `[->++>]` from (x, 0) |
| ⌊x/2⌋ | `halfComputes`, using `-[-->+>]` from (x, 0) |
| x mod 2 | Impossible, `noParity` |
| 1 for a prime, 0 otherwise | Impossible, `noPrimality` |
| x² and 2^x | Impossible, `noSquare` and `noExponential` |
| ⌊√x⌋ and ⌊log₂ x⌋ | Impossible, `noSqrt` and `noLog` (Lean sets log₂ 0 = 0) |
| gcd(x, y) from (x, y) | Impossible, `noGcd` |

Both examples leave the answer in the other counter. In the second,
the leading decrement changes x to max(x − 1, 0). The loop counts
pairs, rounding up. This gives ⌊x/2⌋ even for x = 0.

## Why parity is impossible

By `Computes.shape`, every such f is eventually constant or there are
positive integers K and D and a threshold T such that

    f(x + K) = f(x) + D    for every x ≥ T.

This follows from the [family theorem](two_counter_decidability.md).
Its constant case allows missing outputs. Totality supplies an output for
every input, so above the threshold they must all agree. In the other
case one counter is fixed and the other satisfies the equation.

A bounded function cannot satisfy the equation with positive D.
Consequently every bounded output is eventually constant
(`Computes.bounded`). A yes/no answer can change only finitely many times
(`Computes.boolean`). Parity changes at every step. For primality, take a
prime q beyond the threshold and compare q with 2q. For gcd, fix y = 2.
The answer alternates between 1 and 2.

For squares and powers of two, the difference at distance K keeps growing.
Square roots and logarithms are unbounded but have arbitrarily long
constant stretches. These are necessary conditions on outputs. Whether
they can be sharpened to an exact characterisation is a separate question.

## How long can a terminating run take?

Fix any program P. There are constants A and B depending only on P such
that every terminating run from (x, y) satisfies

    current + other + 1 ≤ A (x + y + 1)     at every step, including the last
    steps               ≤ B (x + y + 1)².

The program need not halt on every input. The first bound measures counter
values. In binary, storing the counters takes O(log(x + y + 2)) bits.
The time bound counts commands as in `Spec.step`, including executed
brackets. It treats a bracket jump as one command regardless of how the
interpreter finds the matching bracket.

1. **Innermost loops.** If the body leaves the pointer in place, the
   tested counter follows one map of the form max(x − m, 0) + n. If the
   body swaps the counters, the even and odd tests follow two orbits
   of the same two-pass map. A terminating loop starting at (x, y)
   makes at most 2x + 1 passes. See [FlatCost.lean](../lean/counters/Counters/FlatCost.lean).
2. **Nested loops.** After a complete pass, the last inner loop and the
   straight-line code following it leave one counter fixed. If the outer
   loop tests that constant it either exits after the first pass or
   never halts. Otherwise the loop heads have the form (u, a).
   [Orbits.lean](../lean/counters/Counters/Orbits.lean) bounds u by its
   value at the first such head plus a program-dependent constant.
   For an eventually linear update with D < K, large values decrease.
   With D > K, sufficiently large values force divergence. For D = K,
   revisiting a residue modulo K at a larger value while staying above
   the threshold would repeat that segment forever, shifted upwards.
   Each new residue therefore needs at most one extra step’s worth of
   growth in the bound. Below the threshold there are only finitely many
   possible inputs to the body, so the argument can restart.
3. **Inside each pass.** [Peak.lean](../lean/counters/Counters/Peak.lean)
   combines the loop-head bound with the inductive bound on each body
   and continuation. This controls temporary values too.
4. **Counting configurations.** [Time.lean](../lean/counters/Counters/Time.lean)
   transfers the bound to the flat machine. Its two command lists always
   reconstruct the original program. Their split position and the two
   counter values determine the entire configuration. A terminating
   deterministic run cannot repeat a configuration before its first halt.
   Counting possible triples gives `Growth.linearSpace_quadraticTime`.

## A program that takes quadratic time

On (n, 0), `[-[->+>]>]` first halts after exactly **3n² + n + 1** commands
([Growth.tight](../lean/counters/Counters/Tight.lean)). With n = 0 it
skips the loop in one step. With n = 1 it takes five steps. For n ≥ 2
the first outer pass decrements n, transfers the remaining n − 1 units
and swaps back. Each transfer executes six commands, including both
brackets. The outer pass takes 6(n − 1) + 4 steps before the next
opening bracket. The first four counts are 1, 5, 15 and 31.

This program takes quadratic time and ends with both counters zero.
The upper bound is tight even though no fixed program can return n².
It does not bound the dependence on program length in the
[two-counter busy beaver](turing_completeness.md).

## Checking the results

From `lean/counters/` with Lean 4.36.0, build the project and replay
the modules individually.

```sh
lake build
for m in Functions FlatCost Orbits Peak Time Tight Checks
do
  lake env leanchecker "Counters.$m" || exit 1
done
```

[Checks.lean](../lean/counters/Counters/Checks.lean) prints the axioms.
Lean's kernel and nanoda also checked an export of the 13 results from
`Computes.shape` through `Growth.tight` (6,115 declarations) allowing
only `propext`, `Classical.choice` and `Quot.sound`.

[Related work](related_work.md) compares different input conventions,
jump instructions and measures of running time.
