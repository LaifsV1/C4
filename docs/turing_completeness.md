# Turing completeness

C4 is Turing complete, and three of its four counters are already enough.
With only two counters, halting is decidable (for balanced programs without
I/O), so two are not enough.
Both are proved in Lean, in [`lean/counters`](../lean/counters): the first
as a simulation of every two-counter Minsky machine (which are universal by
Minsky's theorem), the second as a decision procedure, explained in
[two_counter_decidability.md](two_counter_decidability.md).

This replaces the argument once given in the README: that two counters are
enough "by simulating four counters using two". That is Minsky's theorem for
counter machines with arbitrary jumps. It doesn't carry over to C4's `[ ]`
loops, because every loop exit leaves the tested counter at 0.

## (A) C4 is Turing complete. Three counters are enough.

**In Lean** (`Counters/Universal.lean`):

```lean
theorem universal (hk : 3 ≤ k) (prog : List Ins) (a b : Nat) :
    RHalts k (compile k prog a b) ↔ MHalts prog a b
```

`prog` is any two-counter Minsky machine, and `compile k prog a b` is a C4 program
for a ring of `k ≥ 3` counters that halts exactly when `prog` halts from registers
`a, b`. With `k = 4` this is C4 itself; the program only uses three of the
counters. Since two-counter Minsky machines are universal (Minsky 1967), so is
C4 with three counters. The ring machine is in `Counters/Ring.lean`; it is the
machine of `C4/Semantics.lean` with `k` counters and no I/O.

The Lean proof follows the construction below, specialised to two registers
(primes 2 and 3). It covers halting only. The rest of Theorem A is tested but
not proved in Lean:

- any number of registers;
- the final counter encoding the registers;
- that no decrement saturates;
- that the unused counters stay 0. The proof keeps them at 0, but the
  statement doesn't mention them.

**Theorem A.** There is a computable map from Minsky machines M with input
registers r to C4 programs P(M, r). P is balanced, uses only counters 1 to 3,
never decrements a zero counter (so saturation is never used), and has
nesting depth m+2. P halts exactly when M halts on r, and the final value of
counter 1 encodes M's final registers. The same code with `<` written as `>>`
runs on a ring of 3 counters.

The chain of reductions is Minsky machine → Conway-style Collatz function →
Johansen's 3-cell brainfuck → C4.

1. **Minsky → Collatz (direct, no FRACTRAN).** Take a machine with K states
   and registers r_j, each with its own prime P_j, and let D = ∏P_j. Encode
   the configuration as n = K·x + s, with x = ∏P_j^{r_j} and s the state.
   The modulus is m = K·D. For a residue i = K·t + s (so x = D·q + t), the
   new value is f(m q + i) = a_i q + b_i:
   - inc r_j → s': `(P_j m, K P_j t + s', 1)`
   - dec r_j → s' / s'' when P_j | t: `(m/P_j, K t/P_j + s', 1)`
   - dec r_j → s' / s'' otherwise: `(m, K t + s'', 1)`
   - halt: `(m, i, 0)`

   P_j divides x exactly when it divides t. So one f-step is exactly one
   machine step. The third component c_i = 0 means halt. All a_i > 0 and
   all b_i ≥ 0.
2. **Collatz → C4.** This is Johansen's `collatzToBF`, transcribed with
   `<` = `>>>`. The cells are X0, X1, X2, and the program is
   `>>+[- S_0 >[-<+>]>]`. Here
   S_i = `[-<a_i+>] c_i+ < b_i+ < [-> b_i- [a_i- >+<] > c_i- S_{i+1} ]` and
   S_m = `++<<[->+<]`.

   **Invariant** (checked by tracing): at the top of the outer loop, after
   its `-`, the state is (X0, X1, X2) = (R, 0, v). Here R is the part of n
   not yet consumed and v is the number of full blocks of m already
   consumed. On entry to S_i the pointer is at X2 = v:
   - X1 becomes a_i v + b_i, and X2 becomes c_i.
   - If R = 0, the remainder is i. The `[` at X0 skips, every enclosing
     `]` sees X0 = 0, and the outer tail moves X1 to X0. This gives
     (a_i v + b_i, 0, c_i), so the outer loop repeats iff c_i = 1. A repeat
     starts on f(n) with v = 0, because X2 = 1 is "v+1" with v = 0.
   - If R > 0, the branch takes 1 from R, cancels b_i, divides X1 = a_i v
     exactly by a_i back into X2 = c_i + v, removes c_i, and recurses into
     S_{i+1} with X2 = v.
   - S_m means m units have been consumed. It sets X2 = v+2, so the next
     outer pass sees v+1, and it moves R back through X1 to X0.

   Every `-` follows an increment of at least that amount, or divides an
   exact multiple (a_i > 0). So **no decrement ever saturates**. The
   pointer stays in X0..X2.

**Tests.** The compiler and test scripts are not in the repository.
- **Random tables, 4-counter ring.** 127 random Collatz tables (m ≤ 5)
  were compiled and run with a checking interpreter. In every case counter
  1 equals the reference value, there were 0 saturating decrements, and
  counter 4 was never touched.
- **Random tables, 3-counter ring.** 96 more tables were run on a ring of
  3 with `<` = `>>`. All passed.
- **Minsky machines on the real `c4` binary.** A unary print tail was added
  to the output.
  - `DIV3` (8 states, 2 registers, m = 48, depth 50) computes
    (a mod 3, a div 3) for a = 0..5, 7, 10, 12. The a = 12 run has
    n0 = 32768 and takes 37 s.
  - `MOD` (6 states, 3 registers, m = 180, depth 182, about 190 KB of
    code) computes a mod b for (3,2), (5,2), (4,3), (2,3).
  - All outputs match the Minsky reference.

**What it needs:**
- 3 counters.
- No saturation.
- Nesting depth that grows with the modulus m (unbounded over all programs).
- No I/O, and no unmatched brackets.

The input goes in as a prefix of `+`s.

## (B) C4 on 2 counters is not Turing complete. Halting is decidable.

For balanced, I/O-free programs on a ring of two counters, halting is
decidable from any start state. Only this case is proved in Lean. The proof, and its Lean formalisation, are in
[two_counter_decidability.md](two_counter_decidability.md). The key fact is
that every loop exit leaves the tested counter at 0. So a loop containing
another loop either runs its body once, never stops, or always stops in the
same state.

The two cases below are argued on paper only, not in Lean:

- **Unbalanced brackets add nothing.** Unmatched `]`s all come before
  unmatched `[`s, and both sit at top level. So the program has the form
  B0 ]u B1 ]u … Bk [u C1 [u … Cl:
  - `B0 ]u B1` behaves like the balanced `B0[B0]B1`, and so on recursively.
  - Each `[u` is a one-shot "halt if zero" that runs once.
- **I/O.** `.` has no effect on the state. `,` with an empty input is the
  clamp map x ↦ 0. Finite input should be handled the same way, but that
  hasn't been written out.

This matches Ørjan Johansen's 2011 remark on Talk:Brainfuck: "I doubt that 2
will work because once you have passed the first ], a cell will be zero …".

What if we reverse the loop test? On two counters halting is still
decidable. Allow both tests and two counters suffice for universality.
[Loop guards](loop_guards.md) gives the construction and the Lean proofs.

## (C) The two-counter busy beaver is computable

Because halting is decidable, so is the busy beaver function for two
counters, unlike the four-counter BB. `Counters/BB2.lean` defines `bb2 n`: it
runs `decide2` on every program of size `n` and, for those that halt, takes
the number of steps. Then it proves `bb2 n` is the busy beaver, for every `n`:

```lean
-- every balanced program of size n that halts has halted after bb2 n steps
theorem bb2_upper (hp : Balanced p) (hn : p.length = n)
    (hh : ∃ k, halted (iter k (start p))) : halted (iter (bb2 n) (start p))
-- some balanced program of size n halts after exactly bb2 n steps
theorem bb2_attained (n : Nat) : ∃ p, Balanced p ∧ p.length = n ∧
    halted (iter (bb2 n) (start p)) ∧ ∀ k < bb2 n, ¬ halted (iter k (start p))
```

Programs start with both counters at 0, and steps are counted as in
[busy_beaver.md](busy_beaver.md).

**Values.** The kernel can't evaluate `bb2` (`decide2` searches with
`Nat.find`, which uses well-founded recursion), so specific values are not
Lean theorems. `#eval` gives n = 0..7. Up to n = 16 they were computed by an
enumeration in C (not in the repository): every balanced program is run for
10,000 steps, exact repeated states count as non-halting, and every program
left over is settled by `decide2` run with `lake env lean --run` (479 million
of them at n = 16; none halts). The enumeration agrees with `#eval bb2` for
n ≤ 7, and the champions' step counts agree with `Spec.lean`.

| n | 1–4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| BB₂(n) | n | 8 | 12 | 16 | 20 | 24 | 30 | 45 | 66 | 94 | 125 | 163 | 204 |

**Lower bound (proved).** `Counters/BB2Lower.lean` proves that BB₂ grows at
least exponentially:

```lean
theorem bb2_lower (hn : 0 < n) : 2 ^ ((n - 1) / 8) ≤ bb2 n
```

The witness is r × `+` followed by k blocks `[->++>]>`. On two counters `>`
swaps them, so each block doubles the current counter, and the program halts
with r·2ᵏ in a counter. Every step adds at most 1 to the sum of the counters,
so it ran for at least that many steps, and `bb2_upper` gives the bound. The
proof never counts the loops' steps.

**Growth.** From n = 11 to 16 the observed champions are
`a+[b+[->]b+>]` with a = 1 (even n) or 2 (odd n), giving 10b² + 9b + 8 for
even n, b = (n − 8)/2, and 10b² + 19b + 16 for odd n, b = (n − 9)/2.

Each block `[->` m×`+` `>]>` multiplies the current counter by m in
m + 6 commands of program text, starting with the other counter zero.
The tail `[-[->+>]>]` takes exactly 3v² + v + 1 steps from (v, 0),
[proved in Lean](two_counter_functions.md). A backward jump executes
the opening bracket again. The tail leaves both counters zero.

For example, one initial `+`, k blocks with m = 7 and the tail give
11 + 13k commands and at least 3·7^(2k) steps. Padding at the end with
up to 12 increments gives a lower bound of c·(7^(2/13))^n for large n,
where 7^(2/13) is about 1.34901. This argument uses the tail theorem
and the arithmetic of the blocks. The separate Lean theorem
`bb2_lower` above uses doubling.

The following examples were run with `Spec.step`. Start with a increments,
then use the listed multipliers in order and finish with the tail.

| Commands | a | Multipliers | Steps |
|---|---|---|---|
| 24 | 4 | 4 | 826 |
| 25 | 5 | 4 | 1,272 |
| 34 | 9 | 9 | 19,901 |
| 40 | 6 | 6, 6 | 140,655 |

At n = 24 the earlier quadratic family takes 720 steps. The table gives
lower bounds only. The quadratic time bound for a fixed program allows
constants depending on its text. Whether BB₂ is at most exponential in
program length and whether its champions become periodic in n remain open
here.

## How the proofs were checked

The proofs were written with an AI assistant, so they were reviewed with
separate reviewers that were given the code but not the conclusions, and asked
to try to break them (December 2026).

**Trust.** No `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`partial`, `opaque`, macros, `set_option` or instance overrides anywhere in
`lean/counters`; the only notation is `⬝` for sequencing programs. `lake build`
prints the axioms behind each theorem:

```
'Counters.decide2_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Counters.decide2_ring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Counters.bb2_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Counters.bb2_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Counters.bb2_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Counters.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's standard axioms. `leanchecker` (lean4checker, shipped with
the toolchain) replays the compiled proofs through the kernel again, outside
the build; `leanchecker --fresh Counters.Checks`, which also replays
everything imported from Lean core and Mathlib, passes in about two minutes.
The proofs also pass an independent kernel, nanoda 0.4.17 (written in Rust,
also shipped with the toolchain): `leanexport Counters.Checks --` the three
theorems exports their 7,947 declarations with all dependencies, and
`nanoda_bin` checks them with only `propext`, `Classical.choice` and
`Quot.sound` permitted, in about three seconds. `BB2.lean` was added after
these runs and was checked the same way: `leanchecker Counters.BB2` passes,
and nanoda checks the five theorems' 8,020 declarations. `BB2Lower.lean`
came later still: `leanchecker Counters.BB2Lower` passes, and nanoda checks
all six theorems' 8,061 declarations. The reviews below predate `BB2.lean`
and `BB2Lower.lean` and don't cover them.

**Statements.** The risk with a machine-checked proof is a statement that says
less than intended. Two reviewers read `Spec.lean` and `Ring.lean` line by line
against the interpreter (`src/C4.ml`) and `lean/C4/Semantics.lean`, and found
nothing wrong:

- The machines match C4: saturating `-`, `>` as a rotation, `[ ]` with the
  same `seek`, halting when the program runs out, start from zeros.
- `decide2` is an ordinary computable function (a fuel search with a Boolean
  certificate checker); classical logic appears only in the proof that the
  search stops.
- The Minsky machine is the standard one, with a real zero test, so it is
  universal. `compile` is a total function that never looks at whether the
  machine halts.
- No spec name is redefined or shadowed.

`Ring2.lean` was added after review to close a gap they noted: the two-counter
theorem is about a machine with a swap, and `decide2_ring` restates it for the
ring machine of `Ring.lean` with two counters.

**Tests.** The proofs show the decider and compiler are right about the Lean
machines; the tests check that those machines are C4. No disagreements were
found:

- `decide2` against bounded runs of the Lean machine and of the OCaml
  interpreter (two-counter `>` run as `>>` on four counters): every balanced
  program up to 8 symbols, random programs up to 30 symbols, and 561 loop-heavy
  variants, about 1.1 million program/start pairs in all.
- The Lean ring machine with 4 counters against the interpreter on every
  program up to 7 symbols (counters and step counts identical), and with 2
  counters against `Spec.lean` state by state.
- `compile` for 9 Minsky machines, 72 inputs, with k = 3, 4, 5; for k = 4 also
  run as `.c4` text in the interpreter. Halting and final counters matched.

A test can only confirm "doesn't halt" up to its step bound; for those cases
the proof is the guarantee.

**Not machine-checked.**

- That the Lean machines are the OCaml interpreter. This is checked by reading
  and testing only.
- Minsky's theorem that two-counter machines are universal is cited, not
  formalised.
