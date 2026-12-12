import C4.Semantics

namespace C4
open Cmd

theorem step_of_halted {c : Config} (h : halted c) : step c = c := by
  unfold halted at h; unfold step; simp [h]

theorem iter_succ' (k : Nat) (c : Config) : iter (k + 1) c = step (iter k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => show iter (k + 1) (step c) = _; rw [ih]; rfl

theorem iter_add (a b : Nat) (c : Config) : iter (a + b) c = iter b (iter a c) := by
  induction a generalizing c with
  | zero => simp [iter]
  | succ a ih => rw [Nat.add_right_comm]; show iter (a + b) (step c) = _; rw [ih]; rfl

theorem iter_of_halted {c : Config} (h : halted c) (k : Nat) : iter k c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ', ih, step_of_halted h]

/-- Once halted, always halted. -/
theorem halted_mono {c : Config} {j k : Nat} (hjk : j ≤ k) (h : halted (iter j c)) :
    halted (iter k c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [iter_add, iter_of_halted h]; exact h

/-- The step count is unique. -/
theorem HaltsAt.unique {p : List Cmd} {k k' : Nat} (h : HaltsAt p k) (h' : HaltsAt p k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hl | he | hg
  · exact absurd h.1 (h'.2 k hl)
  · exact he
  · exact absurd h'.1 (h.2 k' hg)

theorem firstHalt.go_spec : ∀ (fuel k0 k : Nat) (c : Config), firstHalt.go fuel k0 c = some k →
    k0 ≤ k ∧ halted (iter (k - k0) c) ∧ ∀ j < k - k0, ¬ halted (iter j c)
  | fuel, k0, k, c, h => by
    unfold firstHalt.go at h
    by_cases hc : c.new = []
    · simp [hc] at h; subst h
      exact ⟨Nat.le_refl _, by simp [iter, halted, hc], fun j hj => by omega⟩
    · simp [hc] at h
      match fuel, h with
      | f + 1, h =>
        obtain ⟨h1, h2, h3⟩ := go_spec f (k0 + 1) k (step c) h
        refine ⟨by omega, ?_, ?_⟩
        · have : k - k0 = (k - (k0 + 1)) + 1 := by omega
          rw [this]; exact h2
        · intro j hj
          cases j with
          | zero => simpa [iter, halted] using hc
          | succ j => exact h3 j (by omega)

theorem firstHalt_spec {p : List Cmd} {fuel k : Nat} (h : firstHalt fuel (init p) = some k) :
    HaltsAt p k := by
  obtain ⟨_, h2, h3⟩ := firstHalt.go_spec fuel 0 k (init p) h
  simp only [Nat.sub_zero] at h2 h3
  exact ⟨h2, h3⟩

end C4
