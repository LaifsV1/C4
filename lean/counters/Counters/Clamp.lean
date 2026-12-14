import Counters.Big
import Mathlib.Logic.Function.Iterate

/-!
# Clamp maps and straight-line code

Every composition of `+` and saturating `-` on one counter is a clamp map `x ↦ x - m + n`.
Straight-line code acts on the two cells by a clamp map each, possibly swapping them.
-/

namespace Counters

structure Cl where
  m : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Cl

def ap (f : Cl) (x : Nat) : Nat := x - f.m + f.n

def id : Cl := ⟨0, 0⟩
def inc : Cl := ⟨0, 1⟩
def dec : Cl := ⟨1, 0⟩

/-- `g.comp f` is `g` after `f`. -/
def comp (g f : Cl) : Cl := ⟨f.m + (g.m - f.n), g.n + (f.n - g.m)⟩

@[simp] theorem ap_id (x) : id.ap x = x := by simp [ap, id]
@[simp] theorem ap_inc (x) : inc.ap x = x + 1 := by simp [ap, inc]
@[simp] theorem ap_dec (x) : dec.ap x = x - 1 := by simp [ap, dec]

@[simp] theorem ap_comp (g f : Cl) (x) : (g.comp f).ap x = g.ap (f.ap x) := by
  simp only [ap, comp]; omega

theorem ap_mono (f : Cl) {x y} (h : x ≤ y) : f.ap x ≤ f.ap y := by simp only [ap]; omega

/-- Reaching zero: only maps with `n = 0` and `m > 0` can. -/
def Hits (f : Cl) : Prop := f.n = 0 ∧ 0 < f.m

instance (f : Cl) : Decidable f.Hits := inferInstanceAs (Decidable (_ ∧ _))

theorem iter_pos (f : Cl) (hf : ¬ f.Hits) : ∀ k x, 0 < x → 0 < (f.ap)^[k] x := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have := ih x hx
    simp only [Hits, not_and] at hf
    simp only [ap]
    by_cases h : f.n = 0
    · have := hf h; omega
    · omega

theorem iter_hits (f : Cl) (hf : f.Hits) (k x) : (f.ap)^[k] x = x - k * f.m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ap, hf.1, Nat.add_zero, Nat.sub_sub, Nat.succ_mul]

theorem iter_ge (f : Cl) (k x) : x - k * f.m ≤ (f.ap)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [ap, Nat.succ_mul]; omega

theorem iter_large (f : Cl) (k x) (hx : k * f.m ≤ x) : (f.ap)^[k] x = x - k * f.m + k * f.n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by rw [Nat.succ_mul] at hx; omega)]
    simp only [ap, Nat.succ_mul] at hx ⊢; omega

/-- Above `k * m`, `k` steps of `f` translate. -/
theorem iter_shift (f : Cl) (k x d) (hx : k * f.m ≤ x) :
    (f.ap)^[k] (x + d) = (f.ap)^[k] x + d := by
  rw [iter_large f k x hx, iter_large f k (x + d) (by omega)]; omega

/-- A clamp map either reaches a fixed point or strictly decreases. -/
theorem fix_or_lt (f : Cl) (hmn : f.n ≤ f.m) (x) : f.ap (f.ap x) = f.ap x ∨ f.ap x < x := by
  simp only [ap]; omega

theorem iter_const (f : Cl) (hmn : f.n ≤ f.m) (x) :
    ∀ N, x + 1 ≤ N → (f.ap)^[N] x = (f.ap)^[x + 1] x := by
  have key : ∀ j, f.ap ((f.ap)^[j + 1] x) = (f.ap)^[j + 1] x ∨ (f.ap)^[j + 1] x + (j + 1) ≤ x := by
    intro j
    induction j with
    | zero =>
      rcases fix_or_lt f hmn x with h | h
      · left; simpa using h
      · right; show f.ap x + 1 ≤ x; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply' _ (j + 1)]
      rcases ih with h | h
      · left; rw [h, h]
      · rcases fix_or_lt f hmn ((f.ap)^[j + 1] x) with h' | h'
        · left; exact h'
        · right; omega
  have hfix : f.ap ((f.ap)^[x + 1] x) = (f.ap)^[x + 1] x := by
    rcases key x with h | h
    · exact h
    · omega
  intro N hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hfix d

theorem iter_lin (f : Cl) (hmn : f.m < f.n) (x) :
    ∀ N, (f.ap)^[N + 1] x = f.ap x + N * (f.n - f.m) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ap, Nat.succ_mul]; omega

end Cl

/-! ## Straight-line code -/

def loopFree : Prog → Bool
  | .nil => true
  | .inc p | .dec p | .swap p => loopFree p
  | .loop _ _ => false

/-- `(P, Q, par)`: `P` acts on the cell that started current, `Q` on the other one,
and `par` says whether they end swapped. -/
def sl : Prog → Cl × Cl × Bool
  | .nil => (Cl.id, Cl.id, false)
  | .inc p => let r := sl p; (r.1.comp Cl.inc, r.2.1, r.2.2)
  | .dec p => let r := sl p; (r.1.comp Cl.dec, r.2.1, r.2.2)
  | .swap p => let r := sl p; (r.2.1, r.1, !r.2.2)
  | .loop _ p => sl p

def slf (r : Cl × Cl × Bool) (s : State) : State :=
  if r.2.2 then (r.2.1.ap s.2, r.1.ap s.1) else (r.1.ap s.1, r.2.1.ap s.2)

theorem exec_sl : ∀ {p : Prog}, loopFree p → ∀ {s t}, Exec p s t ↔ t = slf (sl p) s
  | .nil, _, s, t => by
    constructor
    · intro h; cases h; simp [slf, sl]
    · intro h; simp [slf, sl] at h; subst h; exact .nil _
  | .inc p, h, (c, o), t => by
    rw [show Exec (.inc p) (c, o) t ↔ Exec p (c + 1, o) t from ⟨fun h => by cases h; assumption, .inc⟩,
      exec_sl (p := p) h]
    simp only [sl, slf]; by_cases hb : (sl p).2.2 = true <;> simp [hb]
  | .dec p, h, (c, o), t => by
    rw [show Exec (.dec p) (c, o) t ↔ Exec p (c - 1, o) t from ⟨fun h => by cases h; assumption, .dec⟩,
      exec_sl (p := p) h]
    simp only [sl, slf]; by_cases hb : (sl p).2.2 = true <;> simp [hb]
  | .swap p, h, (c, o), t => by
    rw [show Exec (.swap p) (c, o) t ↔ Exec p (o, c) t from ⟨fun h => by cases h; assumption, .swap⟩,
      exec_sl (p := p) h]
    simp only [sl, slf]; by_cases hb : (sl p).2.2 = true <;> simp [hb]
  | .loop _ _, h, _, _ => by simp [loopFree] at h

/-! ## Loops with straight-line bodies -/

theorem loop_runs {b : Prog} {f : State → State} (hf : ∀ s, Exec b s (f s)) :
    ∀ {s t}, Exec (.loop b .nil) s t ↔
      ∃ k, t = f^[k] s ∧ (f^[k] s).1 = 0 ∧ ∀ j < k, (f^[j] s).1 ≠ 0 := by
  intro s t
  constructor
  · intro h
    generalize hq : Prog.loop b .nil = q at h
    induction h with
    | skip hp => cases hq; cases hp; exact ⟨0, rfl, rfl, by simp⟩
    | @iter _ _ c o s1 s2 _ hc hb _ hn _ ihl _ =>
      cases hq; cases hn
      obtain ⟨k, rfl, hk, hj⟩ := ihl rfl
      cases (hf _).det hb
      refine ⟨k + 1, by simp, by simpa using hk, fun j hj' => ?_⟩
      cases j with
      | zero => simpa using hc
      | succ j => simpa using hj j (by omega)
    | _ => cases hq
  · rintro ⟨k, rfl, hk, hj⟩
    induction k generalizing s with
    | zero => obtain ⟨c, o⟩ := s; simp at hk; subst hk; exact .skip (.nil _)
    | succ k ih =>
      obtain ⟨c, o⟩ := s
      have hc : c ≠ 0 := hj 0 (by omega)
      refine .iter hc (hf _) ?_ (.nil _)
      exact ih (by simpa using hk) (fun j hj' => by simpa using hj (j + 1) (by omega))

theorem loop_exact {b : Prog} {f : State → State} (hf : ∀ s, Exec b s (f s)) {s k}
    (hk : (f^[k] s).1 = 0) (hj : ∀ j < k, (f^[j] s).1 ≠ 0) {t} :
    Exec (.loop b .nil) s t ↔ t = f^[k] s := by
  constructor
  · intro h; exact (h.det ((loop_runs hf).mpr ⟨k, rfl, hk, hj⟩))
  · rintro rfl; exact (loop_runs hf).mpr ⟨k, rfl, hk, hj⟩

theorem loop_never {b : Prog} {f : State → State} (hf : ∀ s, Exec b s (f s)) {s}
    (h : ∀ j, (f^[j] s).1 ≠ 0) {t} : ¬ Exec (.loop b .nil) s t := by
  intro hl
  obtain ⟨k, -, hk, -⟩ := (loop_runs hf).mp hl
  exact h k hk

/-! ## What a body with a loop leaves behind -/

/-- `some (cur, α)`: every run of `p` ends with `α` in the current cell (`cur = true`) or in
the other cell (`cur = false`). `none` when `p` has no top-level loop. -/
def tailInfo : Prog → Option (Bool × Nat)
  | .nil => none
  | .inc p | .dec p | .swap p => tailInfo p
  | .loop _ p =>
    match tailInfo p with
    | some x => some x
    | none => some (!(sl p).2.2, (sl p).1.ap 0)

theorem tailInfo_none : ∀ {p : Prog}, tailInfo p = none → loopFree p
  | .nil, _ => rfl
  | .inc p, h | .dec p, h | .swap p, h => tailInfo_none (p := p) h
  | .loop _ p, h => by simp only [tailInfo] at h; split at h <;> simp at h

def cellOf (cur : Bool) (s : State) : Nat := if cur then s.1 else s.2

theorem tailInfo_sound : ∀ {p : Prog} {cur α}, tailInfo p = some (cur, α) →
    ∀ {s t}, Exec p s t → cellOf cur t = α
  | .nil, _, _, h, _, _, _ => by simp [tailInfo] at h
  | .inc p, _, _, h, _, _, e => by cases e; exact tailInfo_sound (p := p) h ‹_›
  | .dec p, _, _, h, _, _, e => by cases e; exact tailInfo_sound (p := p) h ‹_›
  | .swap p, _, _, h, _, _, e => by cases e; exact tailInfo_sound (p := p) h ‹_›
  | .loop b p, cur, α, h, s, t, e => by
    obtain ⟨s', hl, hp⟩ := Exec.loop_split.mp e
    simp only [tailInfo] at h
    split at h
    · rename_i x hx; cases h; exact tailInfo_sound hx hp
    · rename_i hx
      have h0 := Exec.loop_zero hl
      rw [exec_sl (tailInfo_none hx)] at hp
      subst hp
      simp at h; obtain ⟨h1, rfl⟩ := h
      obtain ⟨x, y⟩ := s'; simp at h0; subst h0
      cases hpar : (sl p).2.2 <;> cases cur <;> simp_all [cellOf, slf]

end Counters
