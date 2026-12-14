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
