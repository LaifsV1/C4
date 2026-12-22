# Halting is decidable for 2-counter C4

**Status:** proved in Lean, in [`lean/counters`](../lean/counters). This
document is the readable version of that proof. It replaces the proof sketch of
Theorem B in [turing_completeness.md](turing_completeness.md).

The Lean theorem is about the same flat machine as `lean/C4/Semantics.lean`
(the zipper, `seek` and `step`), with two counters and no I/O:

```lean
theorem decide2_spec (p : List Cmd) (hp : Balanced p) (c o : Nat) :
    decide2 p c o = true ↔ Halts p c o
```

`decide2` is an ordinary computable function, and `#eval` runs it. The proof
uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry` and no `native_decide`.

**Scope.** Balanced programs over `+ - > [ ]`, no I/O, on a ring of two counters,
from any start state. `Ring2.lean` checks that this machine is the ring machine
of `Ring.lean` with `k = 2` (there `>` rotates a list of two, i.e. swaps), so
`decide2_ring : Balanced p → (decide2 p 0 0 = true ↔ RHalts 2 p)` states the
result in the same terms as the three-counter theorem.

## Setting

Every instruction acts relative to the pointer, so a state is a pair
(c, o) ∈ ℕ² = (current, other):

- `+` maps c ↦ c+1;
- `-` maps c ↦ max(c−1, 0);
- `>` swaps c and o;
- a loop `[B]` runs B while c ≠ 0. Its test at `[` and at `]` reads c, so
  `[B]` behaves like `while c ≠ 0 do B`.

A program denotes a partial function ⟦P⟧ : ℕ² ⇀ ℕ², where "undefined" means
"never halts". Programs are lists of items, and an item is an instruction or a
loop.

**Observation.** A loop finishes only when its test reads c = 0, whether it
was skipped or exited after some passes. So right after any loop, the current
cell is 0.

**Clamp maps.** A clamp map is m(x) = max(x + a, b), with a ∈ ℤ and b ∈ ℕ.
Clamp maps are closed under composition: m₂∘m₁ = (a₁+a₂, max(b₁+a₂, b₂)).
Iterating gives, for n ≥ 1:

- mⁿ(x) = max(x + na, b + (n−1)a) if a ≥ 0;
- mⁿ(x) = max(x + na, b) if a < 0.

A clamp map m *reaches 0* when a < 0 and b = 0. Then the first k ≥ 0 with
mᵏ(x) = 0 is hit_m(x) = ⌈x/|a|⌉. Otherwise mᵏ(x) > 0 for all k whenever
x > 0, and we write hit_m(x) = ∞ for x > 0 (and hit_m(0) = 0).

**Straight-line code.** Code without loops maps (c, o) to (P c, Q o) if it has
an even number of `>`, and to (Q o, P c) if odd. Here P and Q are clamp maps:
P acts on the cell that started as current, Q on the other. It never moves a
value from one cell to the other.

## Families

Fix a parameter u ∈ ℕ. A **linear function** F, with data (T, K, D, base),
K ≥ 1, D ≥ 1, base ∈ ℕᴷ, is F(T + qK + r) = base[r] + qD for q ≥ 0,
0 ≤ r < K. It is only used for u ≥ T. Facts:

- (L1) F(u) → ∞. For any v there is a computable T′ ≥ T with F(u) ≥ v for
  all u ≥ T′, namely T′ = T + K·⌈(v − min base)/D⌉⁺.
- (L2) For a clamp map m, m∘F is linear from that T′ on: once F ≥ b − a it
  equals F + a.
- (L3) ⌈F/k⌉ is linear with data (T, kK, D, …), since
  F(u + kK) = F(u) + kD.
- (L4) If g : ℕ → ℕ is affine with slope s ≥ 0 for n ≥ n₀, then g∘F is,
  from (L1)'s T′ for v = n₀ on, linear with slope sD if s > 0, and constant
  if s = 0.

A **family** is a function S from {u ≥ T} to ℕ² ∪ {⊥}, given by finite data
T and one of:

- (N) **never**: S(u) = ⊥ for all u ≥ T;
- (C) **constant**: a fixed state σ such that S(u) ∈ {σ, ⊥} for all u ≥ T;
- (V) **variable**: S(u) = (F(u), γ) for all u ≥ T, or S(u) = (γ, F(u)),
  with F linear and γ ∈ ℕ fixed.

Applying a program P to a family means u ↦ ⟦P⟧(S(u)), with ⊥ ↦ ⊥.

## The theorem

**Theorem.** For every program P:

1. **(i)** Given a state s, it is decidable whether ⟦P⟧(s) is defined, and
   if it is, ⟦P⟧(s) is computable.
2. **(ii)** If S is a family, so is ⟦P⟧∘S, possibly with a larger T. Its
   data is computable from S's data.

The proof is by induction on the size of P. A list of items is handled one
item at a time: both properties are closed under composition. For (ii), take
the larger T. So it suffices to treat single instructions and loops `[B]`,
assuming the theorem for B.

**Instructions.** (i) is trivial. For (ii), forms (N) and (C) are clearly
kept. Form (V) is kept by `+` and `>` directly, and by `-` thanks to (L2).

For a loop `[B]`, (i) is proved first and then (ii), since the proof of (ii)
uses (i) for `[B]`. If the current cell is 0, the loop is skipped and
⟦[B]⟧(s) = s. This covers (i) for both cases below, which assume c > 0. A
family of form (N) maps to (N), and one of form (C) with
state σ maps to (C) with state ⟦[B]⟧(σ) (or to (N)). That value is computable
by (i). So for (ii) only the form (V) needs work. If the tested cell (the
current one) is the constant γ = 0, the loop is skipped. Otherwise the loop is
entered for every u ≥ T, after raising T by (L1) when the current cell is F.

### Case 1: B is straight-line (innermost loop)

The parts of this case marked "That settles (i)" are not used in Lean, which
settles (i) for innermost loops with Dickson's lemma instead (see "Deciding
halting"). The parts for (ii) are what Lean proves.

Let P and Q be B's clamp maps.

**Even number of `>`.** One pass maps (c, o) ↦ (P c, Q o), and the k-th test
reads Pᵏ(c). From c > 0, the loop runs N = hit_P(c) passes and ends in
(0, Q^N(o)), or never halts if N = ∞. That settles (i).

For (ii):

- **(F, γ):** if P doesn't reach 0, the result is (N). Otherwise
  N(u) = ⌈F(u)/|a_P|⌉ is linear by (L3). The result is (0, g(N(u))) with
  g(n) = Qⁿ(γ). By the iteration formula, g is affine for n ≥ n₀:
  - slope a_Q if a_Q > 0 (n₀ = 1);
  - slope 0 if a_Q = 0 (n₀ = 1);
  - constant b_Q from n₀ = max(1, ⌈(γ − b_Q)/|a_Q|⌉) if a_Q < 0.

  By (L4) the result has form (V) or (C).
- **(γ, F):** N = hit_P(γ) is a fixed number. The result is either (N), or
  (0, Q^N∘F), which is (V) by (L2) applied N times.

**Odd number of `>`.** One pass maps (c, o) ↦ (Q o, P c). Let R = Q∘P and
S = P∘Q. By induction on k, after 2k passes the state is (Rᵏ c, Sᵏ o), and
after 2k+1 passes it is (Q Sᵏ o, P Rᵏ c) = (Rᵏ Q o, P Rᵏ c), using
Q∘(P∘Q)ᵏ = (Q∘P)ᵏ∘Q. So the tests read two chains of the same map R:

- after pass 2k (k ≥ 1): Rᵏ(c);
- after pass 2k+1 (k ≥ 0): Rᵏ(Q o).

With k_c = hit_R(c) and k_y = hit_R(Q o), the loop stops after pass
t = min(2k_c, 2k_y + 1). The final state is (0, S^{k_c}(o)) if t = 2k_c, and
(0, P R^{k_y}(c)) if t = 2k_y + 1. It never halts if both are ∞. That
settles (i).

For (ii), the key point is that both chains use the same map R. So if R
reaches 0, both hitting times are finite. If R doesn't, the only finite one is
a chain that starts at 0.

- **(F, γ):** k_y = hit_R(Q γ) is a fixed number or ∞.
  - If R reaches 0: k_y is finite, and k_c(u) = ⌈F(u)/|a_R|⌉ → ∞. Once
    F > |a_R|·k_y (L1), we have t = 2k_y + 1 for all u. The result is
    (0, P∘R^{k_y}∘F), which is (V) by (L2).
  - If R doesn't reach 0: k_c = ∞. The result is (0, P∘R^{k_y}∘F) if
    Q γ = 0, and (N) otherwise.
- **(γ, F):** k_c = hit_R(γ) is a fixed number or ∞.
  - If k_c is finite, R reaches 0 (γ > 0). Then k_y(u) = ⌈Q F(u)/|a_R|⌉ → ∞
    by (L2) and (L1). Once k_y ≥ k_c, t = 2k_c for all u. The result is
    (0, S^{k_c}∘F), which is (V).
  - If k_c = ∞, R doesn't reach 0, so k_y is finite only when Q F(u) = 0.
    That fails for large u. The result is (N).

So in the odd case the constant cell always decides when the loop stops.

### Case 2: B contains a loop

Let L be B's last top-level loop, and B = B₁ L B₂ with B₂ straight-line.
When L finishes, its current cell is 0 (Observation). So after any complete pass
of B, the state is B₂ applied to (0, w): the cell that was 0 holds
α := P₂(0), a constant fixed by the text, and the other holds some value.
If B₂ has an even number of `>`, the α cell is the current one, and we say the
loop **tests α**. If odd, it **tests w**.

Let s₁ = ⟦B⟧(s), which exists by (i) for B, and stop with "never" if B
doesn't halt from s.

- **Tests α, α = 0.** The loop stops after one pass: ⟦[B]⟧(s) = s₁.
- **Tests α, α > 0.** Every completed pass leaves α > 0 in the tested cell,
  so the loop never exits.
- **Tests w (forgetful).** Every completed pass ends in (v, α) for some v.
  So from the second pass on, the loop iterates
  Φ(v) := first component of ⟦B⟧(v, α), with Φ(v) = ⊥ when B doesn't halt
  from (v, α). It stops when v = 0, in the state (0, α).

For (ii) on a family S of form (V): by (ii) for B, ⟦B⟧∘S is a family. The
first two cases give ⟦B⟧∘S itself, or (N). The forgetful case gives (C) with
σ = (0, α), because every halting run ends in (0, α).

The rest of the proof is (i) in the forgetful case: deciding whether the orbit
v₁ = first component of s₁, v_{n+1} = Φ(vₙ), reaches 0.

### Deciding halting

Halting is semi-decidable: run an interpreter with more and more fuel. The
Lean proof makes *not* halting semi-decidable too. A fuel-bounded checker
answers "never halts" only when it has found a certificate. `decide2` takes the
least fuel at which either side answers.

- **Soundness:** each certificate implies the run never halts.
- **Completeness:** every run that never halts has a certificate. This is
  argued classically, so no explicit bounds are needed.

The checker walks the program from the start state. Loops are handled as
follows:

- **Innermost loop.** Run passes. The certificate is an earlier pass state
  that is ≤ the current state in both counters, with no test reading 0 in
  between. Straight-line code is monotone, so from then on every test reads
  at least as much as it did in that stretch, and the loop never stops.
  Completeness is Dickson's lemma: any infinite sequence in ℕ² has such a
  pair.
- **The body leaves α in the tested cell.** Run one pass. If α > 0 the loop
  never stops; if α = 0 it stops after that pass.
- **Forgetful loop.** Follow the orbit v₁, Φ(v₁), …, where each Φ(v) comes
  from running B. It answers "never" if B never halts at some orbit value
  (checked recursively), or if one of these holds at the current value v ≠ 0:
  1. **Repeat:** v occurred earlier in the orbit.
  2. **Window** (Ψ has form (V) with D ≥ K): v ≥ T and Φ(w) > w for the K
     values w = v, …, v + K − 1. Since
     Φ(w + K) − (w + K) = Φ(w) − w + (D − K), this gives Φ(w) > w for every
     w ≥ v, so the orbit increases forever.
  3. **Shift** (Ψ has form (V) with D = K): an earlier orbit value u < v with
     v − u a multiple of K, and every orbit value from u to v at least T.
     Above T, Φ commutes with adding multiples of K. So the stretch from u
     to v repeats forever, shifted up by v − u each time.

  Here Ψ is the summary of B applied to the identity family u ↦ (u, α), from
  (ii). Every defined value of Ψ has second component α, so in form (V) the
  variable is the first component, and Φ = F above T.

**Completeness for an infinite orbit.** Suppose the orbit never reaches 0, B
halts at every value, and no value repeats. Then the orbit is injective, so
only finitely many of its values are below T, and from some point on they are
all ≥ T. The cases:

- **Ψ has form (C).** Two consecutive values ≥ T have the same image, which
  contradicts injectivity.
- **Ψ has form (V) with the variable in the second cell.** Impossible,
  because the second cell is always α.
- **D > K.** Φ(w) > w for all large w (from the formula above). The orbit is
  unbounded, so it reaches that region, and the window certificate holds.
- **D = K.** Some residue mod K is hit infinitely often. Within that residue
  class a later value exceeds an earlier one, and the shift certificate holds.
- **D < K.** Φ(w) < w for all large w, so the orbit is bounded. This
  contradicts injectivity.

## How the Lean proof is organised

| file | contents |
|---|---|
| `Spec.lean` | the machine and the statement's definitions (the only part to trust) |
| `Big.lean` | structured semantics `Exec` and a fuel-bounded interpreter |
| `Bridge.lean` | the flat `seek` machine halts exactly when `Exec` does |
| `Clamp.lean` | clamp maps `x ↦ x − m + n`, straight-line code, loops over it |
| `Summ.lean`, `Sound.lean`, `Inner.lean`, `SummSound.lean` | families and property (ii) |
| `Check.lean`, `CheckSound.lean` | the "never halts" checker and its soundness |
| `Complete.lean` | completeness of the checker |
| `Main.lean` | parsing, `decide2` and `decide2_spec` |
| `Ring2.lean` | the same result for the ring machine of `Ring.lean` with two counters |

The Lean proof makes three simplifications to the argument above:

- The forms (N) and (C) are merged into one, "at most one state".
- A linear function is only required to satisfy F(u + K) = F(u) + D above T.
  Thresholds come from the crude bound F(u) ≥ q for u ≥ T + qK.
- Clamp maps are written x ↦ x − m + n with truncated subtraction, which is
  the same family as max(x + a, b).

**Tests.** `decide2`, run with `#eval`, agrees with brute force on 9,450
runs: every program up to length 6 without `+-`, `>>` or `[]`, from starting
values 0 to 2. A "never halts" answer was compared with brute force running
200,000 steps without halting.

## Consequence

One procedure, `decide2`, decides halting for every balanced 2-counter
program from every start state. So 2-counter C4 is not Turing complete under
any computable encoding of input into the start state.

The same family theorem bounds the outputs of total programs. For
example, a two-counter program can compute ⌊x/2⌋ but cannot always
return x mod 2. [What can two counters compute?](two_counter_functions.md)
also gives a tight quadratic time bound for each fixed program.

## Why the old Lemma 3 isn't needed

The earlier sketch tried to describe the output of every loop as a function
of u, including forgetful loops with periodic ⊥ sets. Here a forgetful loop
always exits in the fixed state (0, α), so its family is (C) whatever its ⊥
set. The ⊥ set is never inspected: (i) decides it point by point. Linear
families only pass through straight-line code, innermost loops, and loops
that run at most once.
