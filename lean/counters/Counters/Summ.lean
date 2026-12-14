import Counters.Clamp
import Mathlib.Tactic.SplitIfs

/-!
# Summaries of families of runs (property (ii))

A family is a relation `u ↦ state` (states reached from a start state depending on `u`).
`Holds sh fam` says the family has shape `sh` for `u ≥ T`:

* `one T`: at most one state, whatever `u ≥ T` is (this includes "never halts");
* `lin sc γ T K D`: exactly the state `(F u, γ)` (or `(γ, F u)` if `sc = false`), with
  `F (u + K) = F u + D`.
-/

namespace Counters

def cdiv (x m : Nat) : Nat := (x + m - 1) / m

theorem le_cdiv_mul {x m : Nat} (hm : 0 < m) : x ≤ cdiv x m * m := by
  have := Nat.div_add_mod (x + m - 1) m
  have := Nat.mod_lt (x + m - 1) hm
  simp only [cdiv]; rw [Nat.mul_comm]; omega

theorem mul_lt_of_lt_cdiv {x m j : Nat} (hm : 0 < m) (h : j < cdiv x m) : j * m < x := by
  have : (j + 1) * m ≤ x + m - 1 := (Nat.le_div_iff_mul_le hm).mp h
  rw [Nat.succ_mul] at this; omega

theorem cdiv_pos {x m : Nat} (hm : 0 < m) (hx : 0 < x) : 0 < cdiv x m := by
  simp only [cdiv]; exact Nat.div_pos (by omega) hm

theorem cdiv_add {x m D : Nat} (hm : 0 < m) : cdiv (x + m * D) m = cdiv x m + D := by
  simp only [cdiv]
  rw [show x + m * D + m - 1 = x + m - 1 + D * m by rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_right _ _ hm]

/-! ## Linear functions -/

def LinF (T K D : Nat) (F : Nat → Nat) : Prop := ∀ u, T ≤ u → F (u + K) = F u + D

theorem LinF.mono {T T' K D F} (h : LinF T K D F) (hT : T ≤ T') : LinF T' K D F :=
  fun u hu => h u (by omega)

theorem LinF.add_mul {T K D F} (h : LinF T K D F) : ∀ q u, T ≤ u → F (u + q * K) = F u + q * D := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    intro u hu
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih u hu, Nat.succ_mul]; omega

theorem LinF.ge {T K D F} (h : LinF T K D F) (hD : 0 < D) : ∀ v u, T + v * K ≤ u → v ≤ F u := by
  intro v u hu
  have := h.add_mul v (u - v * K) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  have : v ≤ v * D := Nat.le_mul_of_pos_right v hD
  omega

/-- Composing with a map that translates above `θ`. -/
theorem LinF.comp {T K D F} (h : LinF T K D F) (hD : 0 < D) (g : Nat → Nat) (θ : Nat)
    (hg : ∀ x, θ ≤ x → g (x + D) = g x + D) : LinF (T + θ * K) K D (fun u => g (F u)) := by
  intro u hu
  simp only
  rw [h u (by omega), hg _ (h.ge hD θ u hu)]

theorem LinF.cdiv {T K D F m} (h : LinF T K D F) (hm : 0 < m) :
    LinF T (K * m) D (fun u => cdiv (F u) m) := by
  intro u hu
  simp only
  rw [Nat.mul_comm K m, h.add_mul m u hu, cdiv_add hm]

/-! ## Families and shapes -/

abbrev Fam := Nat → State → Prop

def app (p : Prog) (fam : Fam) : Fam := fun u t => ∃ s, fam u s ∧ Exec p s t

def orient (sc : Bool) (x γ : Nat) : State := if sc then (x, γ) else (γ, x)

inductive Shape
  | one (T : Nat)
  | lin (sc : Bool) (γ T K D : Nat)
  deriving DecidableEq, Repr

def Shape.T : Shape → Nat
  | .one T => T
  | .lin _ _ T _ _ => T

def Holds : Shape → Fam → Prop
  | .one T, fam => ∀ u v x y, T ≤ u → T ≤ v → fam u x → fam v y → x = y
  | .lin sc γ T K D, fam => 0 < K ∧ 0 < D ∧
      ∃ F, LinF T K D F ∧ ∀ u, T ≤ u → ∀ x, fam u x ↔ x = orient sc (F u) γ

theorem Holds.congr {sh f g} (h : ∀ u, sh.T ≤ u → ∀ x, f u x ↔ g u x) (hf : Holds sh f) :
    Holds sh g := by
  cases sh with
  | one T =>
    intro u v x y hu hv hx hy
    exact hf u v x y hu hv ((h u hu x).mpr hx) ((h v hv y).mpr hy)
  | lin sc γ T K D =>
    obtain ⟨hK, hD, F, hF, hfam⟩ := hf
    exact ⟨hK, hD, F, hF, fun u hu x => (h u hu x).symm.trans (hfam u hu x)⟩

theorem Holds.one_mono {T T' fam} (h : Holds (.one T) fam) (hT : T ≤ T') : Holds (.one T') fam :=
  fun u v x y hu hv => h u v x y (by omega) (by omega)

theorem Holds.one_app {T fam} (p : Prog) (h : Holds (.one T) fam) : Holds (.one T) (app p fam) := by
  rintro u v x y hu hv ⟨s, hs, hx⟩ ⟨s', hs', hy⟩
  cases h u v s s' hu hv hs hs'
  exact hx.det hy

theorem Holds.never {T fam} (h : ∀ u, T ≤ u → ∀ x, ¬ fam u x) : Holds (.one T) fam :=
  fun u _ x _ hu _ hx => absurd hx (h u hu x)

theorem Holds.lin_mono {sc γ T T' K D fam} (h : Holds (.lin sc γ T K D) fam) (hT : T ≤ T') :
    Holds (.lin sc γ T' K D) fam := by
  obtain ⟨hK, hD, F, hF, hfam⟩ := h
  exact ⟨hK, hD, F, hF.mono hT, fun u hu => hfam u (by omega)⟩

/-! ## The summarizer -/

def incS : Shape → Shape
  | .one T => .one T
  | .lin true γ T K D => .lin true γ T K D
  | .lin false γ T K D => .lin false (γ + 1) T K D

def decS : Shape → Shape
  | .one T => .one T
  | .lin true γ T K D => .lin true γ (T + K) K D
  | .lin false γ T K D => .lin false (γ - 1) T K D

def swapS : Shape → Shape
  | .one T => .one T
  | .lin sc γ T K D => .lin (!sc) γ T K D

/-- An innermost loop with clamp data `r`, entered for all `u ≥ T`. -/
def innerS (r : Cl × Cl × Bool) (sc : Bool) (γ T K D : Nat) : Shape :=
  let P := r.1
  let Q := r.2.1
  let R := Q.comp P
  let S := P.comp Q
  if r.2.2 = false then
    if sc then
      if P.Hits then
        if Q.m < Q.n then .lin false 0 T (K * P.m) (D * (Q.n - Q.m))
        else .one (T + (γ + 1) * P.m * K)
      else .one T
    else
      if P.Hits then .lin false 0 (T + cdiv γ P.m * Q.m * K) K D
      else .one T
  else
    if sc then
      let z := Q.ap γ
      let k := cdiv z R.m
      if z = 0 ∨ R.Hits then .lin false 0 (T + (k * R.m + P.m + 1) * K) K D
      else .one T
    else
      if R.Hits then
        let k := cdiv γ R.m
        .lin false 0 (T + (Q.m + k * R.m + k * S.m + 1) * K) K D
      else .one (T + (Q.m + 1) * K)

def entryT (sc : Bool) (T K : Nat) : Nat := if sc then T + K else T

theorem le_entryT (sc T K) : T ≤ entryT sc T K := by simp only [entryT]; split <;> omega

def loopS (b : Prog) (sb : Shape → Shape) : Shape → Shape
  | .one T => .one T
  | .lin sc γ T K D =>
    if sc = false ∧ γ = 0 then .lin sc γ T K D
    else
      match tailInfo b with
      | some (true, α) => if α = 0 then sb (.lin sc γ (entryT sc T K) K D) else .one (entryT sc T K)
      | some (false, _) => .one (entryT sc T K)
      | none => innerS (sl b) sc γ (entryT sc T K) K D

def summ : Prog → Shape → Shape
  | .nil, sh => sh
  | .inc p, sh => summ p (incS sh)
  | .dec p, sh => summ p (decS sh)
  | .swap p, sh => summ p (swapS sh)
  | .loop b p, sh => summ p (loopS b (summ b) sh)

/-! ## Thresholds only grow -/

theorem innerS_T (r sc γ T K D) : T ≤ (innerS r sc γ T K D).T := by
  simp only [innerS]; split_ifs <;> simp [Shape.T]

theorem loopS_T (b : Prog) (sb : Shape → Shape) (hsb : ∀ sh, sh.T ≤ (sb sh).T) :
    ∀ sh, sh.T ≤ (loopS b sb sh).T
  | .one T => Nat.le_refl _
  | .lin sc γ T K D => by
    have hT1 := le_entryT sc T K
    simp only [loopS]
    split
    · exact Nat.le_refl _
    · split
      · split
        · exact Nat.le_trans hT1 (hsb (.lin sc γ (entryT sc T K) K D))
        · exact hT1
      · exact hT1
      · exact Nat.le_trans hT1 (innerS_T _ _ _ _ _ _)

theorem summ_T : ∀ (p : Prog) (sh : Shape), sh.T ≤ (summ p sh).T
  | .nil, _ => Nat.le_refl _
  | .inc p, sh => Nat.le_trans (by
      cases sh with
      | one => exact Nat.le_refl _
      | lin sc => cases sc <;> exact Nat.le_refl _) (summ_T p _)
  | .dec p, sh => Nat.le_trans (by
      cases sh with
      | one => exact Nat.le_refl _
      | lin sc => cases sc <;> simp [decS, Shape.T]) (summ_T p _)
  | .swap p, sh => Nat.le_trans (by cases sh <;> exact Nat.le_refl _) (summ_T p _)
  | .loop b p, sh => Nat.le_trans (loopS_T b (summ b) (summ_T b) sh) (summ_T p _)

end Counters
