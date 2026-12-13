import C4.Prefix

/-!
# Programs ending in `+`, `-` or `>`

If `p = q ++ [c]` with `c` not a bracket, then `p` halts at most one step after `q`: the two runs
agree step for step (with `c` waiting at the end of `p`), except that a forward `seek` running off
the end of `q` also runs off the end of `p`, and then both halt at once. So such programs never
beat `BB(n - 1) + 1`.
-/

namespace C4
open Cmd

theorem seek_snoc (close c : Cmd) (hc : c ≠ close) : ∀ (d : Int) (src dst : List Cmd),
    seek close d (src ++ [c]) dst =
      ((seek close d src dst).1 ++ [c], (seek close d src dst).2) ∨
    ((seek close d (src ++ [c]) dst).1 = [] ∧ (seek close d src dst).1 = [])
  | d, [], dst => by
    right
    simp only [List.nil_append, seek]
    simp [hc]
  | d, x :: src, dst => by
    unfold seek
    by_cases hx : x = close ∧ d = 0
    · left; simp [hx]
    · simp only [hx, ite_false, List.cons_append]
      exact seek_snoc close c hc _ src (x :: dst)

/-- One step of `q ++ [c]` from a configuration that is `q`'s with `c` appended. -/
theorem step_snoc (c : Cmd) (hT : c ≠ T) (hJ : c ≠ J) (cfg : Config) (h : ¬ halted cfg) :
    step (ext [c] cfg) = ext [c] (step cfg) ∨
    (halted (step (ext [c] cfg)) ∧ halted (step cfg)) := by
  unfold halted at h ⊢
  unfold step ext
  match hn : cfg.new with
  | [] => exact absurd hn h
  | I :: _ => left; simp [hn]
  | D :: _ => left; simp [hn]
  | N :: _ => left; simp [hn]
  | Out :: _ => left; simp [hn]
  | In :: _ => left; simp only [hn, List.cons_append]; split <;> simp
  | T :: rest =>
    simp only [hn, List.cons_append]
    by_cases hz : cfg.r1 = 0
    · simp only [hz, ite_true]
      rcases seek_snoc J c hJ 0 rest (T :: cfg.old) with e | ⟨e1, e2⟩
      · left; rw [e]
      · right; simp [e1, e2]
    · left; simp [hz]
  | J :: rest =>
    simp only [hn, List.cons_append]
    by_cases hz : cfg.r1 = 0
    · left; simp [hz]
    · left
      simp only [hz, ite_false]
      have := seek_dst_append T [c] 0 cfg.old (J :: rest)
      simp only [List.cons_append] at this
      rw [this]

theorem exists_first (c : Config) : ∀ j, halted (iter j c) →
    ∃ m, halted (iter m c) ∧ ∀ i < m, ¬ halted (iter i c)
  | 0, h => ⟨0, h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, h => by
    by_cases hj : halted (iter j c)
    · exact exists_first c j hj
    · refine ⟨j + 1, h, fun i hi hh => hj (halted_mono (by omega) hh)⟩

theorem halted_step_single (c : Cmd) (hT : c ≠ T) (hJ : c ≠ J) (cfg : Config)
    (h : cfg.new = [c]) : halted (step cfg) := by
  unfold halted step
  rw [h]
  cases c with
  | T => exact absurd rfl hT
  | J => exact absurd rfl hJ
  | In => simp only; split <;> rfl
  | _ => rfl

theorem snoc_inv {q : List Cmd} {c : Cmd} (hT : c ≠ T) (hJ : c ≠ J) :
    ∀ j, iter j (init (q ++ [c])) = ext [c] (iter j (init q)) ∨
      (halted (iter j (init (q ++ [c]))) ∧ halted (iter j (init q))) := by
    intro j
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [iter_succ', iter_succ']
      rcases ih with e | ⟨h1, h2⟩
      · by_cases hq : halted (iter j (init q))
        · right
          refine ⟨?_, by rw [step_of_halted hq]; exact hq⟩
          rw [e]
          exact halted_step_single c hT hJ _ (by unfold halted at hq; simp [ext, hq])
        · rw [e]
          rcases step_snoc c hT hJ _ hq with e' | ⟨h1, h2⟩
          · left; exact e'
          · right; exact ⟨h1, h2⟩
      · right; rw [step_of_halted h1, step_of_halted h2]; exact ⟨h1, h2⟩

theorem suffix_bound {q : List Cmd} {c : Cmd} (hT : c ≠ T) (hJ : c ≠ J) {k : Nat}
    (hk : HaltsAt (q ++ [c]) k) : ∃ kq, HaltsAt q kq ∧ k ≤ kq + 1 := by
  have inv := snoc_inv (q := q) hT hJ
  have hk1 := hk.1
  by_cases hq : ∃ j, halted (iter j (init q))
  · obtain ⟨j, hj⟩ := hq
    obtain ⟨m, hm, hfirst⟩ := exists_first (init q) j hj
    refine ⟨m, ⟨hm, hfirst⟩, ?_⟩
    -- q ++ [c] has halted by step m + 1
    have hP : halted (iter (m + 1) (init (q ++ [c]))) := by
      rcases inv m with e | ⟨h1, _⟩
      · rw [iter_succ', e]
        unfold halted at hm
        exact halted_step_single c hT hJ _ (by simp [ext, hm])
      · exact halted_mono (Nat.le_succ m) h1
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · exact absurd hP (hk.2 (m + 1) hlt)
    · omega
  · rcases inv k with e | ⟨_, h2⟩
    · rw [e] at hk1
      unfold halted ext at hk1
      simp only [List.append_eq_nil_iff] at hk1
      exact absurd ⟨k, hk1.1⟩ hq
    · exact absurd ⟨k, h2⟩ hq

end C4
