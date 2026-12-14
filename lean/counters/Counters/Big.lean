import Counters.Spec

/-!
# Structured semantics

`Exec t s t'`: the syntax tree `t` run from state `s = (current, other)` halts in `t'`.
`evalN` is a fuel-bounded interpreter for it.
-/

namespace Counters

abbrev State := Nat × Nat

inductive Exec : Prog → State → State → Prop
  | nil (s) : Exec .nil s s
  | inc {p c o t} : Exec p (c + 1, o) t → Exec (.inc p) (c, o) t
  | dec {p c o t} : Exec p (c - 1, o) t → Exec (.dec p) (c, o) t
  | swap {p c o t} : Exec p (o, c) t → Exec (.swap p) (c, o) t
  | skip {b p o t} : Exec p (0, o) t → Exec (.loop b p) (0, o) t
  | iter {b p c o s s' t} : c ≠ 0 → Exec b (c, o) s → Exec (.loop b .nil) s s' → Exec p s' t →
      Exec (.loop b p) (c, o) t

namespace Exec

theorem det {p s t t'} (h : Exec p s t) (h' : Exec p s t') : t = t' := by
  induction h generalizing t' with
  | nil => cases h'; rfl
  | inc _ ih => cases h'; exact ih ‹_›
  | dec _ ih => cases h'; exact ih ‹_›
  | swap _ ih => cases h'; exact ih ‹_›
  | skip _ ih =>
    cases h' with
    | skip h => exact ih h
    | iter hc => exact absurd rfl hc
  | iter hc _ _ _ ihb ihl ihp =>
    cases h' with
    | skip => exact absurd rfl hc
    | iter _ hb hl hp =>
      cases ihb hb; cases ihl hl; exact ihp hp

theorem loop_split {b p s t} : Exec (.loop b p) s t ↔ ∃ s', Exec (.loop b .nil) s s' ∧ Exec p s' t := by
  constructor
  · intro h
    cases h with
    | skip hp => exact ⟨_, .skip (.nil _), hp⟩
    | iter hc hb hl hp => exact ⟨_, .iter hc hb hl (.nil _), hp⟩
  · rintro ⟨s', h1, h2⟩
    cases h1 with
    | skip h => cases h; exact .skip h2
    | iter hc hb hl hn => cases hn; exact .iter hc hb hl h2

/-- A loop that finishes leaves its current counter at 0. -/
theorem loop_zero {b s t} (h : Exec (.loop b .nil) s t) : t.1 = 0 := by
  generalize hq : Prog.loop b .nil = q at h
  induction h with
  | skip h => cases hq; cases h; rfl
  | iter _ _ _ hp _ ihl _ => cases hq; cases hp; exact ihl rfl
  | _ => cases hq

theorem loop_unfold {b c o t} (hc : c ≠ 0) :
    Exec (.loop b .nil) (c, o) t ↔ ∃ s, Exec b (c, o) s ∧ Exec (.loop b .nil) s t := by
  constructor
  · intro h; cases h with
    | skip => exact absurd rfl hc
    | iter _ hb hl hn => cases hn; exact ⟨_, hb, hl⟩
  · rintro ⟨s, hb, hl⟩; exact .iter hc hb hl (.nil _)

theorem loop_zero_iff {b o t} : Exec (.loop b .nil) (0, o) t ↔ t = (0, o) := by
  constructor
  · intro h; cases h with
    | skip h => cases h; rfl
    | iter hc => exact absurd rfl hc
  · rintro rfl; exact .skip (.nil _)

/-- Invariant principle: a loop started in a set of states that each body run maps back
into, and on which the current counter is never 0, never finishes. -/
theorem loop_inv {b} (I : State → Prop) (hpos : ∀ s, I s → s.1 ≠ 0)
    (hstep : ∀ s s', I s → Exec b s s' → I s') {s t} (hs : I s) :
    ¬ Exec (.loop b .nil) s t := by
  intro h
  generalize hq : Prog.loop b .nil = q at h
  induction h with
  | skip => cases hq; exact hpos _ hs rfl
  | iter _ hb _ _ _ ihl _ => cases hq; exact ihl (hstep _ _ hs hb) rfl
  | _ => cases hq

end Exec

/-- Fuel-bounded interpreter. -/
def evalN : Nat → Prog → State → Option State
  | 0, _, _ => none
  | _ + 1, .nil, s => some s
  | n + 1, .inc p, (c, o) => evalN n p (c + 1, o)
  | n + 1, .dec p, (c, o) => evalN n p (c - 1, o)
  | n + 1, .swap p, (c, o) => evalN n p (o, c)
  | n + 1, .loop b p, (c, o) =>
    if c = 0 then evalN n p (0, o)
    else (evalN n b (c, o)).bind fun s => (evalN n (.loop b .nil) s).bind (evalN n p)

theorem evalN_loop {n b p c o} : evalN (n + 1) (.loop b p) (c, o) =
    if c = 0 then evalN n p (0, o)
    else (evalN n b (c, o)).bind fun s => (evalN n (.loop b .nil) s).bind (evalN n p) := rfl

theorem evalN_sound : ∀ {n p s t}, evalN n p s = some t → Exec p s t
  | 0, _, _, _, h => by simp [evalN] at h
  | n + 1, .nil, s, t, h => by simp [evalN] at h; subst h; exact .nil _
  | n + 1, .inc p, (c, o), t, h => .inc (evalN_sound h)
  | n + 1, .dec p, (c, o), t, h => .dec (evalN_sound h)
  | n + 1, .swap p, (c, o), t, h => .swap (evalN_sound h)
  | n + 1, .loop b p, (c, o), t, h => by
    rw [evalN_loop] at h
    split at h
    · rename_i hc; subst hc; exact .skip (evalN_sound h)
    · rename_i hc; simp only [Option.bind_eq_some_iff] at h
      obtain ⟨s, h1, s', h2, h3⟩ := h
      exact .iter hc (evalN_sound h1) (evalN_sound h2) (evalN_sound h3)

theorem evalN_succ : ∀ {n p s t}, evalN n p s = some t → evalN (n + 1) p s = some t
  | 0, _, _, _, h => by simp [evalN] at h
  | n + 1, .nil, s, t, h => by simpa [evalN] using h
  | n + 1, .inc p, (c, o), t, h => by simp only [evalN] at h ⊢; exact evalN_succ h
  | n + 1, .dec p, (c, o), t, h => by simp only [evalN] at h ⊢; exact evalN_succ h
  | n + 1, .swap p, (c, o), t, h => by simp only [evalN] at h ⊢; exact evalN_succ h
  | n + 1, .loop b p, (c, o), t, h => by
    rw [evalN_loop] at h; rw [evalN_loop]
    split at h
    · rename_i hc; rw [if_pos hc]; exact evalN_succ h
    · rename_i hc; rw [if_neg hc]; simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨s, h1, s', h2, h3⟩ := h
      exact ⟨s, evalN_succ h1, s', evalN_succ h2, evalN_succ h3⟩

theorem evalN_mono {n m p s t} (h : evalN n p s = some t) (hm : n ≤ m) : evalN m p s = some t := by
  induction hm with
  | refl => exact h
  | step _ ih => exact evalN_succ ih

theorem evalN_complete {p s t} (h : Exec p s t) : ∃ n, evalN n p s = some t := by
  induction h with
  | nil s => exact ⟨1, rfl⟩
  | inc _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, h⟩
  | dec _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, h⟩
  | swap _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, h⟩
  | skip _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, by rw [evalN_loop, if_pos rfl]; exact h⟩
  | iter hc _ _ _ ihb ihl ihp =>
    obtain ⟨n1, h1⟩ := ihb; obtain ⟨n2, h2⟩ := ihl; obtain ⟨n3, h3⟩ := ihp
    refine ⟨n1 + n2 + n3 + 1, ?_⟩
    rw [show n1 + n2 + n3 + 1 = (n1 + n2 + n3) + 1 from rfl, evalN_loop, if_neg hc]
    simp only [Option.bind_eq_some_iff]
    exact ⟨_, evalN_mono h1 (by omega), _, evalN_mono h2 (by omega), evalN_mono h3 (by omega)⟩

theorem evalN_none_of_not {n p s} (h : ∀ t, ¬ Exec p s t) : evalN n p s = none := by
  cases e : evalN n p s with
  | none => rfl
  | some t => exact absurd (evalN_sound e) (h t)

end Counters
