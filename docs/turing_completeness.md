# Turing completeness

C4 is Turing complete, and three of its four counters are already enough.
With only two counters, halting looks decidable, so two are not enough.
The first result is proved by a construction that was tested on the real
interpreter. The second is a proof sketch, reviewed but not machine-checked.

This replaces the argument once given in the README: that two counters are
enough "by simulating four counters using two". That is Minsky's theorem for
counter machines with arbitrary jumps. It doesn't carry over to C4's `[ ]`
loops, because every loop exit leaves the tested counter at 0.

## (A) C4 is Turing complete. Three counters are enough.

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

Setting: the program is balanced and I/O-free. The two cells form a ring,
and `>` swaps them.

**Observation 0.** Every instruction acts relative to the pointer. So the
state is just (c, o) = (current, other):
- `>` swaps c and o;
- `+` and `-` act on c;
- brackets test c.

So the pointer bit carries no information.

**Observation 1.** A loop only exits when its `]` sees c = 0. So right
after any loop the state is (0, w): one number.

**Lemma 1 (loops with a subloop forget).** Let `[B]` be a loop whose body
has a top-level subloop, and let L_k be the last one. After L_k the state
is (0, w). The rest of B is straight-line, and straight-line code never
moves value between cells. So the zero cell ends as a constant α (from the
program text), and the w cell ends as a clamp-affine g(w). If the loop's
`]` tests:
- the α cell with α = 0: the body runs at most once. This is an *if*.
- the α cell with α > 0: once the body completes, the loop never exits.
- the g(w) cell: if the loop exits, it exits in the fixed state (0, α).
  This is a *forgetful* loop. Its iterations start from (u, α), so the loop
  iterates a map Φ: N → N ∪ {⊥} until the value reaches 0.

An exhaustive check covered all 41,980 such loops up
to length 10, on all inputs in [0..5]², and found 0 exceptions.

**Lemma 2 (one variable).** Inside the evaluation of Φ, at every top-level
point the state is (F(u), constant), in some order. Straight-line code maps
a cell by x ↦ max(x + a, b), since this form is closed under composition.

**Lemma 3 (eventual quasi-linearity).** For every F arising in Lemma 2
there is a computable T such that one of the following holds:
- (a) for u ≥ T, F(u) = λu + δ(u mod K), with rational λ > 0 and
  periodic δ, all computable;
- (b) for u ≥ T, F(u) ∈ {C, ⊥}: a constant, or a value that is undefined
  whenever a nested loop diverges.

In case (b) the ⊥ set can be periodic or worse. For example,
`[->[-]+>[->-]>]` started from (u, 0) halts iff u is even. This does not
matter: ⊥ is never observed by a zero test, and the decision procedure
evaluates nested loops by recursion on concrete values.

The proof is by induction:
- **Clamp maps** preserve the form.
- **Innermost loop, even shift.** The tested cell iterates
  h(x) = max(x − k, 0), or the loop diverges or exits after one pass. So
  the number of passes is ⌈F(u)/k⌉, or a constant if the tested cell is
  the constant one. The other cell is iterated by
  max(x + a', b') and becomes max(γ + N a', b' + (N−1)a') or max(x + N a', b').
  This is eventually linear in N or eventually constant.
- **Innermost loop, odd shift.** The two cells alternate between maps P
  and Q, and the tests see iterates of R = Q∘P. Each cell's hitting time
  depends only on its own start value, and is a threshold function of it.
  For large u there are three cases:
  - the constant cell hits 0 first at a fixed time, and the u cell gets a
    fixed number of clamp maps;
  - the constant cell never hits 0 but the u cell does, at time
    N(u) ≈ ⌈F(u)/k⌉, and the constant cell gets N(u) clamp maps, which
    is again eventually linear or constant;
  - neither cell hits 0, and the loop diverges.
- **If.** The tested value is eventually constant or tends to ∞, so the
  branch is eventually fixed. The case λ = 0 only arises as "eventually
  constant", so no periodic zero tests can appear.
- **Nested forgetful loop.** Its exit state is fixed, so it yields case
  (b), and everything after it is constant. The first iteration starts
  from (F(u), c), not (u, α), which is why its halting can vary with u.

Composing pieces of this form keeps the form, because ⌈(λu+δ)/k⌉ is again
of that form.

**Theorem B.** Halting of balanced 2-counter C4 from any given (c, o) is
decidable. So 2-counter C4 is not Turing complete under any computable
input encoding.

*Decision procedure*, by recursion on syntax, run on concrete values:
- Straight-line code and if-statements: evaluate directly.
- Innermost loops: closed forms decide them.
- Forgetful loops: iterate Φ. If Φ is eventually constant or ⊥, the orbit
  is bounded after one step, so detect a repeat. If λ > 1, the orbit
  diverges once it exceeds a computable bound. If λ < 1, it always comes
  back below T. If λ = 1, the residues r ↦ r + δ(r) mod K are eventually
  periodic, and the drift over the cycle decides (> 0 escapes, = 0 repeats
  exactly, < 0 comes back down).

So every orbit either repeats, provably escapes, or reaches 0.

**Unbalanced brackets add nothing.** Unmatched `]`s all come before
unmatched `[`s, and both sit at top level. So the program has the form
B0 ]u B1 ]u … Bk [u C1 [u … Cl:
- `B0 ]u B1` behaves like the balanced `B0[B0]B1`, and so on recursively.
- Each `[u` is a one-shot "halt if zero" that runs once.

**I/O.** `.` has no effect on the state. `,` with an empty input is the
clamp map x ↦ 0. The theorem is stated for I/O-free programs; finite input
should be handled the same way, but that hasn't been written out.

**Review.** A separate reviewer attacked this proof. It found that the
original Lemma 3 claimed "constant or ⊥" too strongly, and that the
odd-shift case was missing a subcase. Both are fixed above. The reviewer
also checked:
- about 12,000 fragments, enumerated up to length 7 plus random ones of
  length 11 to 15;
- every output was quasi-linear, and no zero test depended on u
  periodically.

It judged Theorem B very likely correct.

**Status.** Lemma 1 is fully proved and checked exhaustively. Lemmas 2 and 3
and the decision procedure are a proof sketch that we believe is correct.
The decision procedure has not been implemented. This matches Ørjan Johansen's 2011
remark on Talk:Brainfuck: "I doubt that 2 will work because once you have
passed the first ], a cell will be zero …".
