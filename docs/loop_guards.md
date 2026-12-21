# Two counters with complementary loop guards

What changes if a loop can run while its counter is zero? On a ring of
two natural-number counters, either choice of guard alone gives a
decidable halting problem. With both, a program can simulate any
two-counter Minsky machine.

| Constructs available | Halting | Lean result |
|---|---|---|
| `[P]` alone (while nonzero) | Decidable | [`Counters.decide2_spec`](../lean/counters/Counters/Main.lean) |
| `(P)` alone (while zero) | Decidable | [`Mixed.decideZero_spec`](../lean/Guards/ZeroOnly.lean) |
| Both loops | Undecidable | [`Mixed.universal true`](../lean/Guards/MixedLoops.lean) |
| `[P]` and a one-armed `if zero` | Undecidable | [`Mixed.universal false`](../lean/Guards/MixedLoops.lean) |

All programs here are balanced and have no I/O. A state is (current, other).
`+` increments, `-` decrements down to zero and `>` swaps the counters.
Each loop tests the current counter again after its body, even if the body
swapped counters. Parentheses are notation for the variant studied here.
The OCaml interpreter ignores the parentheses and executes the commands
between them as ordinary C4.

See [loop nesting](loop_depth.md) for what happens at bounded depth.

## Why the direction of the test matters

An ordinary loop leaves the current counter at zero on **exit**.
That observation drives the [two-counter decidability proof](two_counter_decidability.md).
A reversed loop has a zero current counter on every **entry into the body**.
So each time it repeats, just one natural number describes the data at
that program location.

With both constructs, we can count down in an ordinary loop and use the
position where the counter hits zero to select an operation. The selected
operation can leave a positive counter behind. That lets it skip all the
remaining choices in this pass. This works even if each zero guard executes
its body at most once per visit.

## Compiling a Minsky machine

The encoding follows [the three-counter construction](turing_completeness.md).
For a machine of length L, let K = L + 1. Encode the program counter s and
registers a, b by

    n = K · 2ᵃ · 3ᵇ + min(s, L).

This number is positive. For m = 6K, write n = mq + r with 0 ≤ r < m.
The residue r gives both the instruction and the factor 2ᵃ · 3ᵇ modulo 6.
Divisibility by 2 or 3 tells us which register is nonzero. Thus each
residue selects a row computing f(n) = Aᵣq + Bᵣ. For example, incrementing
a doubles the factor and sets the new instruction number. A halting row
returns zero. In Lean, `enc_row` proves the arithmetic and `value` turns
the halt flag into a zero result.

### Selecting a row with two counters

Start at (n, 0). The prefix `[->++>]>+` leaves (2n+1, 0). Call these
counters X and Y. The following is pseudocode for the rest of `dispatch`.
The compiler writes out one block per row in increasing order.
`+^k` means k copies of `+`.

```text
[
    - ( transform_0     +^(2m-1) ) -
    - ( transform_1     +^(2m-3) ) -
    ...
    - ( transform_(m-1) +        ) -
    >+>
]
>-
```

On entry to row i's zero guard we have X = 0. Its transformation is

```text
> [ - > +^Aᵢ > ] > [ - > + > ] > +^Bᵢ >
```

The first loop transfers Y into X with a multiplier. The second moves
the result back. Adding Bᵢ leaves (0, AᵢY + Bᵢ). For a halting row, the compiler
uses zero for both coefficients.

Each of the first q passes consumes 2m units of X and adds one to Y.
All zero tests are skipped. The last pass starts at (2r+1, q), so the
first decrement of block r hits zero. After the transformation, the guard
sets X to **2(m−r)−1**, exactly the number of decrements still to come.
This is positive, so the guard exits. Every later test sees a positive
value, and the last decrement brings X to zero.

For example, m = 3 and n = 7 give X = 15, then 9, then 3. In the last
pass the first block leaves 1. The next decrement selects row 1 and
the guard restores X to 3. The three remaining decrements exhaust it.

The final `>+>` and `>-` cancel the extra increment and select the result.
Thus `dispatchRun` gives (f(n), 0). The proof of `branchRun` uses just
one body execution followed by an exit, so the same code works with
a one-armed conditional.

### Iterating the table

The compiler emits the initial encoding in unary and wraps `dispatch` in
one ordinary loop. Every simulated instruction takes a finite number of
target steps. A halting row makes the outer loop exit. Conversely, a finite
execution of the compiled loop must reach a halting row, since all live
encodings are positive. `forward` and `backward` prove the two directions.
The deepest path contains the outer loop, the sweep, a zero guard and
one transfer loop. `depthBound` proves the upper bound of four.
This proof leaves the minimum depth unresolved.

## Deciding halting with while-zero alone

The executable decider uses a bound on the number of passes of each loop.
The bound applies to terminating runs, so exhausting the budget proves
divergence. Inner loops get their own budgets.

For a program P, define a growth allowance C and an output threshold T.

| P | C(P) | T(P) |
|---|---|---|
| Primitive or empty program | 1 | 1 |
| A followed by B | C(A) + C(B) | T(A) + T(B) + C(B) |
| (A) | C(A) | T(A) + C(A) |

**Lifting lemma.** If a terminating run produces a counter value v > T(P),
some positive input counter u satisfies v ≤ u + C(P). Increasing u by
any d ≥ 0 yields a terminating run with that output increased by d and
the other output unchanged. `lifts` proves this by induction on the
execution derivation. For a sequence, the threshold ensures that lifting
through the second part still leaves a large enough intermediate value
to lift through the first.

**Loop case.** Suppose a body A takes (0, y) to (0, w), so the loop repeats.
If w > T(A), the only possible positive source is y. If also w ≥ y,
the body can replay with d = w−y, then 2(w−y), and so on. It keeps
returning with zero current counter. This contradicts termination
(`pump`, `decreases`). Hence every such large w strictly decreases.
This also closes the induction for the lifting lemma. If the remaining
loop produces an output above T(A) + C(A), its source w must exceed
T(A), so lifting can continue back through A to y without accumulating
a growth allowance for every pass.

**Finite search.** Starting at (0, y), every subsequent body entry in
a terminating run has the form (0, w) with w ≤ max(T(A), y). Repeating
a state would repeat its entire future by determinism. Thus at most
max(T(A), y) + 1 body entries suffice. `shorten` proves this bound,
`solveLoop` uses it and `evalCorrect` proves that the evaluator returns
exactly the terminating results, from any initial pair.

Both `evalZero` and `decideZero` require a proof of `onlyZero p = true`.
Lean supplies it automatically for concrete programs. For example,
`decideZero (zero skip) (0, 7)` returns `false` because the empty body
leaves the current counter at zero. Lean rejects `decideZero (loop skip) (0, 7)`
because `loop` is an ordinary while-nonzero loop.

## Checking the results

From the repository root with Lean 4.36.0 installed, run

```sh
cd lean
lake build Guards
lake env leanchecker Guards
```

This target uses the standard library. [Guards.lean](../lean/Guards.lean)
runs examples and prints the axioms for the main results. The separate
[original two-counter proof](../lean/counters/README.md) uses Mathlib.

The four `Mixed` results printed by `Guards.lean` also passed a separate check
with nanoda 0.4.17. We exported them together with `leanexport` and
checked all 3,481 declarations, allowing only `propext`, `Classical.choice`
and `Quot.sound`. Lean's kernel also accepted the same export.

The proofs use structured syntax and the big-step relation `Mixed.Run`.
The compiler builds the input into the program as a unary prefix.
The reduction proves equivalence of halting for each machine and input.
Undecidability follows from the classical undecidability of two-counter
Minsky machine halting (Minsky, *Computation: Finite and Infinite
Machines*, 1967). This last step is outside the Lean formalisation.
