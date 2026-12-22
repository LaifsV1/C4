import Counters.BB2Lower
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Counters.CheckSound
import Mathlib.Data.Nat.Prime.Infinite

/-! Numerical output from either counter, with the other input fixed. -/
namespace Counters

/-- Direct input, fixed auxiliary value and fixed output coordinate. -/
def Computes (p : Prog) (a : Nat) (out : Bool) (f : Nat → Nat) : Prop :=
  ∀ x, ∃ t, Exec p (x,a) t ∧ cellOf out t = f x

def EventuallyConstant (f : Nat → Nat) : Prop :=
  ∃ T c, ∀ x, T ≤ x → f x = c

variable {p : Prog} {a : Nat} {out : Bool} {f : Nat → Nat}

theorem Computes.shape (h : Computes p a out f) :
    EventuallyConstant f ∨ ∃ T K D, 0 < K ∧ 0 < D ∧ LinF T K D f := by
  have hs := summ_sound p _ _ (fam0_holds a)
  generalize heq : summ p (.lin true a 0 1 1) = sh at hs
  cases sh with
  | one T =>
    -- The summary alone permits divergence. Totality supplies a witness at T.
    obtain ⟨t,ht,_⟩ := h T
    left
    refine ⟨T,cellOf out t,fun x hx => ?_⟩
    obtain ⟨u,hu,he⟩ := h x
    rw [← he,hs x T u t hx (le_refl _) (app_fam0.mpr hu) (app_fam0.mpr ht)]
  | lin sc γ T K D =>
    obtain ⟨hk,hd,F,hF,hr⟩ := hs
    have e (x) (hx : T ≤ x) : f x = cellOf out (orient sc (F x) γ) := by
      obtain ⟨t,ht,he⟩ := h x
      rw [← he,(hr x hx t).mp (app_fam0.mpr ht)]
    by_cases hsc : sc = out
    · subst sc
      right
      refine ⟨T,K,D,hk,hd,fun x hx => ?_⟩
      rw [e x hx,e (x+K) (by omega),hF x hx]
      cases out <;> rfl
    · left
      refine ⟨T,γ,fun x hx => ?_⟩
      rw [e x hx]
      cases sc <;> cases out <;> first | rfl | contradiction

theorem Computes.bounded (h : Computes p a out f) (B : Nat) (hb : ∀ n, f n ≤ B) :
    EventuallyConstant f := by
  rcases h.shape with hc | ⟨T,K,D,_,hd,hf⟩
  · exact hc
  have := hf.ge hd (B+1) _ (le_refl _)
  exact False.elim (Nat.not_succ_le_self B (this.trans (hb _)))

theorem Computes.boolean (h : Computes p a out f) (hb : ∀ n, f n = 0 ∨ f n = 1) :
    EventuallyConstant f := h.bounded 1 (by intro n; specialize hb n; omega)

theorem noParity : ¬ Computes p a out (fun x => x % 2) := by
  intro h
  obtain ⟨T,c,hc⟩ := h.bounded 1 (by intro; omega)
  dsimp only at hc
  have := hc T (by omega)
  have := hc (T+1) (by omega)
  omega

theorem noPrimality : ¬ Computes p a out (fun x => if Nat.Prime x then 1 else 0) := by
  intro h
  obtain ⟨T,c,hc⟩ := h.bounded 1 (by intro; split <;> omega)
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes T
  have hh := hp.two_le
  have hn : ¬ Nat.Prime (2*q) := by
    intro he
    have := (Nat.dvd_prime he).mp (show 2 ∣ 2*q from dvd_mul_right _ _)
    omega
  have h1 := hc q hq
  have h2 := hc (2*q) (by omega)
  simp [hp,hn] at h1 h2
  omega

/-- Even the slice with second argument 2 would have to be eventually constant. -/
theorem noGcd : ¬ (∀ y, Computes p y out (fun x => Nat.gcd x y)) := by
  intro h
  obtain ⟨T,c,hc⟩ := (h 2).bounded 2 (fun n => Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 2))
  have even := hc (2*T) (by omega)
  have odd := hc (2*T+1) (by omega)
  dsimp only at even odd
  rw [Nat.gcd_comm,Nat.gcd_rec,show 2*T % 2 = 0 by omega] at even
  rw [Nat.gcd_comm,Nat.gcd_rec,show (2*T+1) % 2 = 1 by omega] at odd
  simp at even odd
  omega

private theorem fixedDifference (h : Computes p a out f) :
    ∃ T K D, 0 < K ∧ LinF T K D f := by
  rcases h.shape with ⟨T,c,hc⟩ | ⟨T,K,D,hK,_,hl⟩
  · exact ⟨T,1,0,by decide,fun x hx => by rw [hc x hx,hc (x+1) (by omega),Nat.add_zero]⟩
  · exact ⟨T,K,D,hK,hl⟩

theorem noSquare : ¬ Computes p a out (fun x => x^2) := by
  intro h
  obtain ⟨T,K,D,hk,hl⟩ := fixedDifference h
  have h1 := hl T (by omega)
  have h2 := hl (T+1) (by omega)
  dsimp only at h1 h2
  have e : (T+1+K)^2 + T^2 = (T+K)^2 + (T+1)^2 + 2*K := by ring
  omega

theorem noExponential : ¬ Computes p a out (fun x => 2^x) := by
  intro h
  obtain ⟨T,K,D,hk,hl⟩ := fixedDifference h
  have h1 := hl T (by omega)
  have h2 := hl (T+1) (by omega)
  dsimp only at h1 h2
  rw [show T+1+K = T+K+1 by omega,pow_succ,pow_succ,h1] at h2
  have hlt : (2:Nat)^T < 2^(T+K) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega


theorem noSqrt : ¬ Computes p a out Nat.sqrt := by
  intro h
  have large (n : Nat) : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_self _
  rcases h.shape with ⟨T,c,hc⟩ | ⟨T,K,D,_,hd,hl⟩
  · have := hc ((T+c+1)^2) ((show T ≤ T+c+1 by omega).trans (large _))
    rw [Nat.sqrt_eq'] at this
    omega
  · have := hl ((T+K)^2) ((Nat.le_add_right _ _).trans (large _))
    rw [Nat.sqrt_add_eq' _ (by omega),Nat.sqrt_eq'] at this
    omega

theorem noLog : ¬ Computes p a out (Nat.log 2) := by
  intro h
  rcases h.shape with ⟨T,c,hc⟩ | ⟨T,K,D,_,hd,hl⟩
  · have hg := Nat.lt_two_pow_self (n := T+c+1)
    have := hc (2^(T+c+1)) (by omega)
    rw [Nat.log_pow (by decide)] at this
    omega
  · have hg := Nat.lt_two_pow_self (n := T+K)
    have := hl (2^(T+K)) (by omega)
    have eq : Nat.log 2 (2^(T+K)+K) = T+K :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    rw [eq,Nat.log_pow (by decide)] at this
    omega

theorem doubleComputes : Computes dbl 0 false (fun x => 2*x) :=
  fun x => ⟨_,dbl_exec x 0,Nat.zero_add _⟩

/-- `-[-->+>]` first subtracts one, then counts pairs rounded up. -/
def half : Prog := .dec (.loop (.dec (.dec (.swap (.inc (.swap .nil))))) .nil)

theorem halfComputes : Computes half 0 false (fun x => x/2) := by
  let body := Prog.dec (.dec (.swap (.inc (.swap .nil))))
  have aux (x y : Nat) : Exec (.loop body .nil) (x,y) (0,y+(x+1)/2) := by
    induction x using Nat.strongRecOn generalizing y with
    | ind x ih =>
      cases x with
      | zero => exact .skip (.nil _)
      | succ x =>
        have e := ih (x-1) (by omega) (y+1)
        rw [show y+(x+1+1)/2 = y+1+(x-1+1)/2 by omega]
        exact .iter (by omega) (.dec (.dec (.swap (.inc (.swap (.nil _)))))) e (.nil _)
  intro x
  exact ⟨_,.dec (aux (x-1) 0),by simp [cellOf]; omega⟩

end Counters
