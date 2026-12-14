import Counters.Sound
import Mathlib.Tactic.Ring

/-!
# Innermost loops preserve shapes
-/

namespace Counters

theorem app_at {p : Prog} {fam : Fam} {T : Nat} {F : Nat → Nat} {sc : Bool} {γ : Nat}
    (hfam : ∀ u, T ≤ u → ∀ x, fam u x ↔ x = orient sc (F u) γ) :
    ∀ u, T ≤ u → ∀ t, app p fam u t ↔ Exec p (orient sc (F u) γ) t := by
  intro u hu t
  constructor
  · rintro ⟨s, hs, h⟩; rwa [(hfam u hu s).mp hs] at h
  · intro h; exact ⟨_, (hfam u hu _).mpr rfl, h⟩

theorem cdiv_zero (m : Nat) : cdiv 0 m = 0 := by
  simp only [cdiv]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem le_cdiv {x m v : Nat} (hm : 0 < m) (h : v * m ≤ x) : v ≤ cdiv x m := by
  simp only [cdiv]; rw [Nat.le_div_iff_mul_le hm]; omega

/-- Membership in a loop's family, given the exact number of passes. -/
theorem mem_loop {b : Prog} {f : State → State} (hf : ∀ s, Exec b s (f s)) {s : State} {k : Nat}
    {target : State} (hk : (f^[k] s).1 = 0) (hj : ∀ j < k, (f^[j] s).1 ≠ 0) (he : f^[k] s = target)
    (x : State) : Exec (.loop b .nil) s x ↔ x = target := by
  rw [loop_exact hf hk hj, he]

theorem never_loop {b : Prog} {f : State → State} (hf : ∀ s, Exec b s (f s)) {fam : Fam} {T : Nat}
    {st : Nat → State} (hat : ∀ u, T ≤ u → ∀ t, app (.loop b .nil) fam u t ↔ Exec (.loop b .nil) (st u) t)
    (h : ∀ u, T ≤ u → ∀ j, (f^[j] (st u)).1 ≠ 0) : Holds (.one T) (app (.loop b .nil) fam) :=
  Holds.never fun u hu x hx => loop_never hf (h u hu) ((hat u hu x).mp hx)

theorem innerS_sound {b : Prog} {r : Cl × Cl × Bool} (hf : ∀ s, Exec b s (slf r s))
    {sc γ T K D} {fam : Fam} {F : Nat → Nat}
    (hK : 0 < K) (hD : 0 < D) (hF : LinF T K D F)
    (hfam : ∀ u, T ≤ u → ∀ x, fam u x ↔ x = orient sc (F u) γ)
    (hpos : sc = true → ∀ u, T ≤ u → 1 ≤ F u) (hγ : sc = false → γ ≠ 0) :
    Holds (innerS r sc γ T K D) (app (.loop b .nil) fam) := by
  have hat := app_at (p := .loop b .nil) hfam
  obtain ⟨P, Q, par⟩ := r
  cases par <;> cases sc <;> simp only [orient, ↓reduceIte, Bool.false_eq_true] at hat <;>
    simp only [innerS, ↓reduceIte, Bool.false_eq_true]
  · -- even, (γ, F)
    have hγ' := hγ rfl
    have hev := slf_even (r := (P, Q, false)) rfl
    by_cases hP : P.Hits
    · rw [if_pos hP]
      have hm := hP.2
      have hG := hF.comp hD ((Q.ap)^[cdiv γ P.m]) (cdiv γ P.m * Q.m)
        (fun x hx => Cl.iter_shift Q _ x D hx)
      refine ⟨hK, hD, _, hG, fun u hu x => ?_⟩
      rw [hat u (by omega)]
      have := le_cdiv_mul (x := γ) hm
      refine mem_loop hf (k := cdiv γ P.m) ?_ ?_ ?_ x
      · simp only [hev, Cl.iter_hits P hP]; omega
      · intro j hj; simp only [hev, Cl.iter_hits P hP]; have := mul_lt_of_lt_cdiv hm hj; omega
      · simp only [hev, Cl.iter_hits P hP, orient, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq,
          and_true]; omega
    · rw [if_neg hP]
      exact never_loop hf hat fun u hu j => by
        simp only [hev]; exact Nat.pos_iff_ne_zero.mp (Cl.iter_pos P hP j _ (Nat.pos_of_ne_zero hγ'))
  · -- even, (F, γ)
    have hev := slf_even (r := (P, Q, false)) rfl
    by_cases hP : P.Hits
    · rw [if_pos hP]
      have hm := hP.2
      have hexit : ∀ u, T ≤ u →
          (slf (P, Q, false))^[cdiv (F u) P.m] (F u, γ) = (0, (Q.ap)^[cdiv (F u) P.m] γ) := by
        intro u hu
        have := le_cdiv_mul (x := F u) hm
        simp only [hev, Cl.iter_hits P hP, Prod.mk.injEq, and_true]; omega
      have hmem : ∀ u, T ≤ u → ∀ x, app (.loop b .nil) fam u x ↔
          x = (0, (Q.ap)^[cdiv (F u) P.m] γ) := by
        intro u hu x
        rw [hat u hu]
        have := le_cdiv_mul (x := F u) hm
        refine mem_loop hf (k := cdiv (F u) P.m) ?_ ?_ (hexit u hu) x
        · simp only [hev, Cl.iter_hits P hP]; omega
        · intro j hj; simp only [hev, Cl.iter_hits P hP]; have := mul_lt_of_lt_cdiv hm hj; omega
      by_cases hQ : Q.m < Q.n
      · rw [if_pos hQ]
        refine ⟨Nat.mul_pos hK hm, Nat.mul_pos hD (by omega),
          fun u => Q.ap γ + (cdiv (F u) P.m - 1) * (Q.n - Q.m), ?_, ?_⟩
        · intro u hu
          have h1 := cdiv_pos hm (hpos rfl u hu)
          have h2 := hF.cdiv hm u hu
          simp only at h2 ⊢
          rw [h2]
          obtain ⟨a, ha⟩ : ∃ a, cdiv (F u) P.m = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
          rw [ha, show a + 1 + D - 1 = a + D by omega, show a + 1 - 1 = a by omega]
          ring
        · intro u hu x
          rw [hmem u hu x]
          have h1 := cdiv_pos hm (hpos rfl u hu)
          rw [show cdiv (F u) P.m = (cdiv (F u) P.m - 1) + 1 by omega, Cl.iter_lin Q hQ]
          simp [orient]
      · rw [if_neg hQ]
        intro u v x y hu hv hx hy
        have key : ∀ w, T + (γ + 1) * P.m * K ≤ w → ∀ z, app (.loop b .nil) fam w z →
            z = (0, (Q.ap)^[γ + 1] γ) := by
          intro w hw z hz
          have hFw := hF.ge hD ((γ + 1) * P.m) w (by simpa [Nat.mul_assoc] using hw)
          rw [hmem w (by omega)] at hz
          rw [hz, Cl.iter_const Q (by omega) γ _ (le_cdiv hm hFw)]
        rw [key u hu x hx, key v hv y hy]
    · rw [if_neg hP]
      exact never_loop hf hat fun u hu j => by
        simp only [hev]; exact Nat.pos_iff_ne_zero.mp (Cl.iter_pos P hP j _ (hpos rfl u hu))
  · -- odd, (γ, F)
    have hγ' := hγ rfl
    have hod := slf_odd (r := (P, Q, true)) rfl
    have hod' := slf_odd' (r := (P, Q, true)) rfl
    simp only at hod hod'
    by_cases hR : (Q.comp P).Hits
    · rw [if_pos hR]
      have hm := hR.2
      have hG := hF.comp hD (((P.comp Q).ap)^[cdiv γ (Q.comp P).m])
        (Q.m + cdiv γ (Q.comp P).m * (Q.comp P).m + cdiv γ (Q.comp P).m * (P.comp Q).m + 1)
        (fun x hx => Cl.iter_shift _ _ x D (by omega))
      refine ⟨hK, hD, _, hG, fun u hu x => ?_⟩
      have hx := hF.ge hD _ u hu
      rw [hat u (by omega)]
      have hc := le_cdiv_mul (x := γ) hm
      refine mem_loop hf (k := 2 * cdiv γ (Q.comp P).m) ?_ ?_ ?_ x
      · simp only [hod, Cl.iter_hits _ hR]; omega
      · intro j hj
        obtain ⟨i, rfl | rfl⟩ := even_or_odd j
        · simp only [hod, Cl.iter_hits _ hR]
          have := mul_lt_of_lt_cdiv hm (show i < cdiv γ (Q.comp P).m by omega); omega
        · simp only [hod']
          have h1 := Cl.iter_ge (Q.comp P) i (Q.ap (F u))
          have h2 : i * (Q.comp P).m ≤ cdiv γ (Q.comp P).m * (Q.comp P).m :=
            Nat.mul_le_mul_right _ (by omega)
          simp only [Cl.ap] at h1 ⊢
          omega
      · simp only [hod, Cl.iter_hits _ hR, orient, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq,
          and_true]; omega
    · rw [if_neg hR]
      refine never_loop hf (fun u hu t => hat u (by omega) t) fun u hu j => ?_
      have hx' := hF.ge hD (Q.m + 1) u hu
      obtain ⟨i, rfl | rfl⟩ := even_or_odd j
      · simp only [hod]
        exact Nat.pos_iff_ne_zero.mp (Cl.iter_pos _ hR i _ (Nat.pos_of_ne_zero hγ'))
      · simp only [hod']
        exact Nat.pos_iff_ne_zero.mp (Cl.iter_pos _ hR i _ (by simp only [Cl.ap]; omega))
  · -- odd, (F, γ)
    have hod := slf_odd (r := (P, Q, true)) rfl
    have hod' := slf_odd' (r := (P, Q, true)) rfl
    simp only at hod hod'
    by_cases hzR : Q.ap γ = 0 ∨ (Q.comp P).Hits
    · rw [if_pos hzR]
      have hθ : ∀ x, (cdiv (Q.ap γ) (Q.comp P).m * (Q.comp P).m + P.m + 1) ≤ x →
          P.m ≤ ((Q.comp P).ap)^[cdiv (Q.ap γ) (Q.comp P).m] x := by
        intro x hx
        rw [Cl.iter_large _ _ _ (by omega)]; omega
      have hG := hF.comp hD (fun x => P.ap (((Q.comp P).ap)^[cdiv (Q.ap γ) (Q.comp P).m] x))
        (cdiv (Q.ap γ) (Q.comp P).m * (Q.comp P).m + P.m + 1) (fun x hx => by
          rw [Cl.iter_shift _ _ x D (by omega), cl_shift P D (hθ x hx)])
      refine ⟨hK, hD, _, hG, fun u hu x => ?_⟩
      have hx := hF.ge hD _ u hu
      rw [hat u (by omega)]
      have hz0 : ((Q.comp P).ap)^[cdiv (Q.ap γ) (Q.comp P).m] (Q.ap γ) = 0 := by
        rcases hzR with hz | hR
        · rw [hz, cdiv_zero]; rfl
        · rw [Cl.iter_hits _ hR]; have := le_cdiv_mul (x := Q.ap γ) hR.2; omega
      refine mem_loop hf (k := 2 * cdiv (Q.ap γ) (Q.comp P).m + 1) ?_ ?_ ?_ x
      · simp only [hod', hz0]
      · intro j hj
        obtain ⟨i, rfl | rfl⟩ := even_or_odd j
        · simp only [hod]
          have := Cl.iter_ge (Q.comp P) i (F u)
          have : i * (Q.comp P).m ≤ cdiv (Q.ap γ) (Q.comp P).m * (Q.comp P).m :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · simp only [hod']
          rcases hzR with hz | hR
          · rw [hz, cdiv_zero] at hj; omega
          · rw [Cl.iter_hits _ hR]
            have := mul_lt_of_lt_cdiv hR.2 (show i < cdiv (Q.ap γ) (Q.comp P).m by omega); omega
      · simp only [hod', hz0, orient, ↓reduceIte, Bool.false_eq_true]
    · rw [if_neg hzR]
      simp only [not_or] at hzR
      exact never_loop hf hat fun u hu j => by
        obtain ⟨i, rfl | rfl⟩ := even_or_odd j
        · simp only [hod]
          exact Nat.pos_iff_ne_zero.mp (Cl.iter_pos _ hzR.2 i _ (hpos rfl u hu))
        · simp only [hod']
          exact Nat.pos_iff_ne_zero.mp (Cl.iter_pos _ hzR.2 i _ (Nat.pos_of_ne_zero hzR.1))

end Counters
