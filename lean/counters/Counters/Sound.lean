import Counters.Summ

/-!
# Soundness of the summarizer: `Holds sh fam → Holds (summ p sh) (app p fam)`
-/

namespace Counters

def app1 (g : State → State) (fam : Fam) : Fam := fun u t => ∃ s, fam u s ∧ t = g s

theorem Holds.one_map {T fam} (g : State → State) (h : Holds (.one T) fam) :
    Holds (.one T) (app1 g fam) := by
  rintro u v x y hu hv ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
  rw [h u v s s' hu hv hs hs']

theorem lin_iff {fam : Fam} {T : Nat} {F : Nat → Nat} {sc : Bool} {γ : Nat} (hfam : ∀ u, T ≤ u → ∀ x, fam u x ↔ x = orient sc (F u) γ)
    (g : State → State) : ∀ u, T ≤ u → ∀ x, app1 g fam u x ↔ x = g (orient sc (F u) γ) := by
  intro u hu x
  constructor
  · rintro ⟨s, hs, rfl⟩; rw [(hfam u hu s).mp hs]
  · rintro rfl; exact ⟨_, (hfam u hu _).mpr rfl, rfl⟩

def gInc (s : State) : State := (s.1 + 1, s.2)
def gDec (s : State) : State := (s.1 - 1, s.2)
def gSwap (s : State) : State := (s.2, s.1)

theorem incS_sound {sh fam} (h : Holds sh fam) : Holds (incS sh) (app1 gInc fam) := by
  cases sh with
  | one T => exact h.one_map _
  | lin sc γ T K D =>
    obtain ⟨hK, hD, F, hF, hfam⟩ := h
    have := lin_iff hfam gInc
    cases sc
    · exact ⟨hK, hD, F, hF, fun u hu x => by rw [this u hu x]; simp [orient, gInc]⟩
    · refine ⟨hK, hD, fun u => F u + 1, fun u hu => by simp [hF u hu]; omega, fun u hu x => ?_⟩
      rw [this u hu x]; simp [orient, gInc]

theorem decS_sound {sh fam} (h : Holds sh fam) : Holds (decS sh) (app1 gDec fam) := by
  cases sh with
  | one T => exact h.one_map _
  | lin sc γ T K D =>
    obtain ⟨hK, hD, F, hF, hfam⟩ := h
    have := lin_iff hfam gDec
    cases sc
    · exact ⟨hK, hD, F, hF, fun u hu x => by rw [this u hu x]; simp [orient, gDec]⟩
    · refine ⟨hK, hD, fun u => F u - 1, fun u hu => ?_, fun u hu x => ?_⟩
      · have h1 := hF.ge hD 1 u (by omega)
        simp only; rw [hF u (by omega)]; omega
      · rw [this u (by omega) x]; simp [orient, gDec]

theorem swapS_sound {sh fam} (h : Holds sh fam) : Holds (swapS sh) (app1 gSwap fam) := by
  cases sh with
  | one T => exact h.one_map _
  | lin sc γ T K D =>
    obtain ⟨hK, hD, F, hF, hfam⟩ := h
    have := lin_iff hfam gSwap
    exact ⟨hK, hD, F, hF, fun u hu x => by rw [this u hu x]; cases sc <;> simp [orient, gSwap]⟩

/-! ## Loops whose body contains a loop -/

theorem loop_alpha_zero {b : Prog} {α} (ht : tailInfo b = some (true, α)) (h0 : α = 0)
    {s t : State} (hs : s.1 ≠ 0) : Exec (.loop b .nil) s t ↔ Exec b s t := by
  obtain ⟨c, o⟩ := s
  rw [Exec.loop_unfold hs]
  constructor
  · rintro ⟨s1, hb, hl⟩
    have := tailInfo_sound ht hb; simp [cellOf] at this
    obtain ⟨x, y⟩ := s1; simp at this; subst this; subst h0
    rw [Exec.loop_zero_iff.mp hl]; exact hb
  · intro hb
    have := tailInfo_sound ht hb; simp [cellOf] at this
    obtain ⟨x, y⟩ := t; simp at this; subst this; subst h0
    exact ⟨_, hb, Exec.loop_zero_iff.mpr rfl⟩

theorem loop_alpha_pos {b : Prog} {α} (ht : tailInfo b = some (true, α)) (h0 : α ≠ 0)
    {s t : State} (hs : s.1 ≠ 0) : ¬ Exec (.loop b .nil) s t := by
  obtain ⟨c, o⟩ := s
  rw [Exec.loop_unfold hs]
  rintro ⟨s1, hb, hl⟩
  refine Exec.loop_inv (fun s => s.1 = α) (fun s h => by simp [h, h0]) (fun s s' _ h => ?_)
    (tailInfo_sound ht hb) hl
  simpa [cellOf] using tailInfo_sound ht h

theorem loop_forget {b : Prog} {α} (ht : tailInfo b = some (false, α))
    {s t : State} (hs : s.1 ≠ 0) (h : Exec (.loop b .nil) s t) : t = (0, α) := by
  obtain ⟨c, o⟩ := s
  rw [Exec.loop_unfold hs] at h
  obtain ⟨s1, hb, hl⟩ := h
  have key : ∀ {x y}, x.2 = α → Exec (.loop b .nil) x y → y = (0, α) := by
    intro x y hx h
    generalize hq : Prog.loop b .nil = q at h
    induction h with
    | skip hp => cases hq; cases hp; simp at hx; rw [hx]
    | iter _ hb' _ hn _ ihl _ =>
      cases hq; cases hn
      exact ihl (by simpa [cellOf] using tailInfo_sound ht hb') rfl
    | _ => cases hq
  exact key (by simpa [cellOf] using tailInfo_sound ht hb) hl

/-! ## Innermost loops -/

theorem slf_even {r : Cl × Cl × Bool} (h : r.2.2 = false) :
    ∀ k c o, (slf r)^[k] (c, o) = ((r.1.ap)^[k] c, (r.2.1.ap)^[k] o) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro c o
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' r.1.ap,
      Function.iterate_succ_apply' r.2.1.ap]
    simp [slf, h]

theorem slf_odd {r : Cl × Cl × Bool} (h : r.2.2 = true) :
    ∀ k c o, (slf r)^[2 * k] (c, o) =
      (((r.2.1.comp r.1).ap)^[k] c, ((r.1.comp r.2.1).ap)^[k] o) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro c o
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Function.iterate_succ_apply' (r.2.1.comp r.1).ap,
      Function.iterate_succ_apply' (r.1.comp r.2.1).ap]
    simp [slf, h]

theorem comm_iter (P Q : Cl) : ∀ k o, Q.ap (((P.comp Q).ap)^[k] o) = ((Q.comp P).ap)^[k] (Q.ap o) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro o
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp

theorem slf_odd' {r : Cl × Cl × Bool} (h : r.2.2 = true) (k c o) :
    (slf r)^[2 * k + 1] (c, o) =
      (((r.2.1.comp r.1).ap)^[k] (r.2.1.ap o), r.1.ap (((r.2.1.comp r.1).ap)^[k] c)) := by
  rw [Function.iterate_succ_apply', slf_odd h]
  simp [slf, h, comm_iter]

theorem even_or_odd (j : Nat) : ∃ i, j = 2 * i ∨ j = 2 * i + 1 :=
  ⟨j / 2, by omega⟩

theorem cl_shift (f : Cl) {x} (d) (hx : f.m ≤ x) : f.ap (x + d) = f.ap x + d := by
  simp only [Cl.ap]; omega

end Counters
