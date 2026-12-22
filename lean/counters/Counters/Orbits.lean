import Counters.CheckSound
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! A terminating orbit of a loop whose body leaves the second counter
fixed cannot rise more than a program-dependent constant above its start. -/
namespace Counters.Growth

variable {b : Prog} {a x y z : Nat}

inductive Route (b : Prog) (a x : Nat) : Nat → Prop
  | start : Route b a x x
  | next {u v : Nat} : Route b a x u → u ≠ 0 → Exec b (u,a) (v,a) → Route b a x v

theorem Route.finishes {t} (r : Route b a x y) (h : Exec (.loop b .nil) (x,a) t) :
    Exec (.loop b .nil) (y,a) t := by
  induction r with
  | start => exact h
  | next _ hu he ih =>
    obtain ⟨_,hb,ht⟩ := (Exec.loop_unfold hu).mp ih
    cases hb.det he
    exact ht

private theorem finiteMax (F : Nat → Nat) (N : Nat) : ∃ B, ∀ i < N, F i ≤ B := by
  induction N with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B + F n,fun i hi => ?_⟩
    by_cases e : i = n
    · subst i; omega
    have := h i (by omega)
    omega

private theorem small (b : Prog) (a T : Nat) :
    ∃ B, ∀ x < T, ∀ y, Exec b (x,a) (y,a) → y ≤ B := by
  classical
  let R (x y : Nat) := Exec b (x,a) (y,a)
  let F (x) := if h : ∃ y, R x y then h.choose else 0
  obtain ⟨B,hB⟩ := finiteMax F T
  refine ⟨B,fun x hx y he => ?_⟩
  have h : ∃ y, R x y := ⟨y,he⟩
  have hh : Exec b (x,a) (F x,a) := by simpa only [F,dite_eq_left h] using h.choose_spec
  have := congrArg Prod.fst (he.det hh)
  exact (show y = F x from this) ▸ hB x hx

def Limited (b : Prog) (a : Nat) :=
  ∃ C, ∀ x y t, Route b a x y → Exec (.loop b .nil) (x,a) t → y ≤ x+C

private theorem limitedOfStep {T : Nat}
    (h : ∀ x ≥ T, ∀ y t, Exec b (x,a) (y,a) → Exec (.loop b .nil) (x,a) t → y ≤ x) :
    Limited b a := by
  obtain ⟨B,hB⟩ := small b a T
  refine ⟨B,fun x y t r hl => ?_⟩
  induction r with
  | start => omega
  | @next u v r hu he ih =>
    by_cases hT : T ≤ u
    · exact (h u hT v t he (r.finishes hl)).trans ih
    · have := hB u (by omega) v he; omega

-- Above T, equal residues have identical displacements. Remember one
-- earlier value per residue, resetting the history after each small value.
private theorem equalSlope {T K γ F} (ht : tailInfo b = some (false,a))
    (hk : 0 < K) (hf : LinF T K K F)
    (he : ∀ x, T ≤ x → ∀ t, Exec b (x,a) t ↔ t = (F x,γ)) : Limited b a := by
  obtain ⟨B,hB⟩ := small b a (T+K)
  have step (u v) (hu : T ≤ u) (h : Exec b (u,a) (v,a)) : v ≤ u+B := by
    induction u using Nat.strongRecOn generalizing v with
    | ind u ih =>
      by_cases e : u < T+K
      · have := hB u e v h; omega
      have ha := (he u hu _).mp h
      simp only [Prod.mk.injEq] at ha
      have h' : Exec b (u-K,a) (F (u-K),a) := (he _ (by omega) _).mpr (by rw [ha.2])
      have := ih (u-K) (by omega) _ (by omega) h'
      have eq := hf (u-K) (by omega)
      rw [Nat.sub_add_cancel (by omega : K ≤ u)] at eq
      omega
  refine ⟨B+K*B,fun x y t r hl => ?_⟩
  let M (S : Finset Nat) := x+B+S.card*B
  suffices ∃ S : Finset Nat, S ⊆ Finset.range K ∧ y ≤ M S ∧
      ∀ i ∈ S, ∃ u, u%K = i ∧ u+B ≤ M S ∧ Path b a (fun w => w ≠ 0 ∧ T ≤ w) u y by
    obtain ⟨S,hS,hy,_⟩ := this
    have hcard := Finset.card_le_card hS
    rw [Finset.card_range] at hcard
    have := Nat.mul_le_mul_right B hcard
    unfold M at hy
    omega
  induction r with
  | start => exact ⟨∅,by simp,by simp [M],by simp⟩
  | @next u v r hu h ih =>
    obtain ⟨S,hS,hm,hist⟩ := ih
    by_cases lo : u < T
    · have := hB u (by omega) v h
      exact ⟨∅,by simp,by simp [M]; omega,by simp⟩
    have hi : T ≤ u := by omega
    have hv := step u v hi h
    by_cases seen : u%K ∈ S
    · obtain ⟨w,hw,hwm,hp⟩ := hist _ seen
      have le : u ≤ w := by
        by_contra! hlt
        have hd : (u-w)%K = 0 := by
          have h1 := Nat.mod_add_div u K
          have h2 := Nat.mod_add_div w K
          rw [show u-w = K*(u/K-w/K) by rw [Nat.mul_sub]; omega,Nat.mul_mod_right]
        exact div_shift ht hk hf he hp hlt hd _ (r.finishes hl)
      refine ⟨S,hS,by omega,fun i hI => ?_⟩
      obtain ⟨w,hw,hwm,hp⟩ := hist i hI
      exact ⟨w,hw,hwm,hp.snoc ⟨hu,hi⟩ h⟩
    · have eq : M (insert (u%K) S) = M S + B := by
        simp [M,Finset.card_insert_of_notMem seen,Nat.add_mul,Nat.add_assoc]
      refine ⟨insert (u%K) S,Finset.insert_subset (Finset.mem_range.mpr (Nat.mod_lt _ hk)) hS,
        by rw [eq]; omega,fun i hI => ?_⟩
      rw [eq]
      rcases Finset.mem_insert.mp hI with rfl | hiS
      · exact ⟨u,rfl,by omega,.one ⟨hu,hi⟩ h⟩
      obtain ⟨w,hw,hwm,hp⟩ := hist i hiS
      exact ⟨w,hw,by omega,hp.snoc ⟨hu,hi⟩ h⟩

private theorem otherSlope {T K D γ F} (ht : tailInfo b = some (false,a))
    (hk : 0 < K) (hf : LinF T K D F)
    (he : ∀ x, T ≤ x → ∀ t, Exec b (x,a) t ↔ t = (F x,γ)) (hne : D ≠ K) :
    Limited b a := by
  obtain ⟨B,hB⟩ := finiteMax F (T+K)
  let N := T+K+B+1
  have drift (u) (hu : T+N*K ≤ u) :
      (D < K → F u ≤ u) ∧ (K < D → u < F u) := by
    let q := (u-T)/K
    let r := T+(u-T)%K
    have hr : r < T+K := Nat.add_lt_add_left (Nat.mod_lt _ hk) _
    have hu' : u = r+q*K := by
      have := Nat.mod_add_div (u-T) K
      unfold r q
      rw [Nat.mul_comm]
      omega
    have hq : N ≤ q := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hbr := hB r hr
    rw [hu',hf.add_mul q r (by unfold r; omega)]
    unfold N at hq
    constructor
    · intro lt
      have := Nat.mul_le_mul_left q lt
      rw [Nat.mul_succ] at this
      omega
    · intro lt
      have := Nat.mul_le_mul_left q lt
      rw [Nat.mul_succ] at this
      omega
  apply limitedOfStep (T := T+N*K)
  intro x hx y t h hl
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · have eq := congrArg Prod.fst ((he x (by omega) _).mp h)
    exact (show y = F x from eq).le.trans ((drift x hx).1 lt)
  · by_cases hz : x = 0
    · have hN : 0 < N := by unfold N; omega
      have := Nat.mul_pos hN hk
      omega
    exact False.elim (div_window ht hk (by omega) hf he hz (by omega)
      (fun i _ => (drift (x+i) (by omega)).2 gt) _ hl)

theorem limited (ht : tailInfo b = some (false,a)) : Limited b a := by
  have hs := summ_sound b _ _ (fam0_holds a)
  generalize eq : summ b (.lin true a 0 1 1) = sh at hs
  cases sh with
  | one T =>
    by_cases h : ∃ u v, T ≤ u ∧ Exec b (u,a) (v,a)
    · obtain ⟨u,v,hu,h⟩ := h
      apply limitedOfStep (T := T+v)
      intro x hx y t he _
      have := hs x u (y,a) (v,a) (by omega) hu (app_fam0.mpr he) (app_fam0.mpr h)
      simp at this
      omega
    · exact limitedOfStep (T := T) fun x hx y _ he _ => False.elim (h ⟨x,y,hx,he⟩)
  | lin sc γ T K D =>
    cases sc
    · obtain ⟨_,_,_,_,e⟩ := hs
      apply limitedOfStep (T := T+γ)
      intro x hx y t he _
      have := (e x (by omega) _).mp (app_fam0.mpr he)
      simp [orient] at this
      omega
    · obtain ⟨hk,_,F,hf,he⟩ := lin_exec hs
      by_cases eq : D = K
      · subst D; exact equalSlope ht hk hf he
      · exact otherSlope ht hk hf he eq

end Counters.Growth
