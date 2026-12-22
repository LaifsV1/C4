import Counters.CheckSound

/-! On a terminating execution an innermost loop makes at most twice
the initial current counter plus one passes, even if the body swaps cells. -/
namespace Counters.Growth

def size (s : State) := s.1+s.2+1

variable {b : Prog} {s u v t : State}

inductive Visit (b : Prog) (s : State) : State → Prop
  | start : Visit b s s
  | next {u v : State} : Visit b s u → u.1 ≠ 0 → Exec b u v → Visit b s v

theorem Visit.finishes (r : Visit b s u) (h : Exec (.loop b .nil) s t) :
    Exec (.loop b .nil) u t := by
  induction r with
  | start => exact h
  | @next w v _ hw he ih =>
    obtain ⟨x,y⟩ := w
    obtain ⟨_,hb,ht⟩ := (Exec.loop_unfold hw).mp ih
    cases hb.det he
    exact ht

private theorem index {f : State → State} (hf : ∀ s, Exec b s (f s)) (r : Visit b s u) :
    ∃ k, u = f^[k] s ∧ ∀ j < k, (f^[j] s).1 ≠ 0 := by
  induction r with
  | start => exact ⟨0,rfl,by omega⟩
  | @next w v _ hw he ih =>
    obtain ⟨k,rfl,hk⟩ := ih
    refine ⟨k+1,by rw [Function.iterate_succ_apply']; exact he.det (hf _),fun j hj => ?_⟩
    by_cases h : j = k
    · subst j; exact hw
    · exact hk _ (by omega)

private theorem vanishes {f : Cl} (h : f.Hits) (c : Nat) : f.ap^[c] c = 0 := by
  rw [Cl.iter_hits _ h]
  have := Nat.mul_le_mul_left c h.2
  omega

private theorem passes {r : Cl × Cl × Bool} {c o k : Nat}
    (h : ((slf r)^[k] (c,o)).1 = 0)
    (hj : ∀ j < k, ((slf r)^[j] (c,o)).1 ≠ 0) : k ≤ 2*c+1 := by
  by_contra! hgt
  have hc : 0 < c := Nat.pos_of_ne_zero (hj 0 (by omega))
  cases hr : r.2.2 with
  | false =>
    rw [slf_even hr] at h
    by_cases hp : r.1.Hits
    · apply hj c (by omega)
      rw [slf_even hr]
      exact vanishes hp c
    · exact (Nat.ne_of_gt (Cl.iter_pos _ hp k _ hc)) h
  | true =>
    by_cases hp : (r.2.1.comp r.1).Hits
    · apply hj (2*c) (by omega)
      rw [slf_odd hr]
      exact vanishes hp c
    obtain ⟨i,rfl | rfl⟩ := even_or_odd k
    · rw [slf_odd hr] at h
      exact (Nat.ne_of_gt (Cl.iter_pos _ hp i _ hc)) h
    · have h1 := hj 1 (by omega)
      rw [slf_odd' hr] at h
      rw [show 1 = 2*0+1 by rfl,slf_odd' hr] at h1
      exact (Nat.ne_of_gt (Cl.iter_pos _ hp i _ (Nat.pos_of_ne_zero h1))) h

theorem flatVisits (h : loopFree b) :
    ∃ C, ∀ s u t, Visit b s u → Exec (.loop b .nil) s t → size u ≤ size s * C := by
  let r := sl b
  let d := r.1.n+r.2.1.n
  have inc (s) : size (slf r s) ≤ size s + d := by
    unfold slf size d
    split <;> simp only [Cl.ap] <;> omega
  have bound (s) (k : Nat) : size ((slf r)^[k] s) ≤ size s + k*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      have := inc ((slf r)^[k] s)
      omega
  have hf (s) : Exec b s (slf r s) := (exec_sl h).mpr rfl
  refine ⟨1+2*d,?_⟩
  rintro ⟨c,o⟩ u t hv hl
  obtain ⟨k,rfl,hk⟩ := index hf hv
  obtain ⟨n,_,hn,hj⟩ := (loop_runs hf).mp hl
  have le : k ≤ n := Nat.le_of_not_gt fun h => hk n h hn
  have := passes hn hj
  have hsize : k ≤ size (c,o)*2 := by simp [size]; omega
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  exact (bound _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hsize) _)

end Counters.Growth
