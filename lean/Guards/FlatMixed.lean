import Guards.Flat
import Guards.ZeroOnly

/-! Flat programs with either interpretation of the extra guard. -/
namespace Rings
open Mixed P

variable {z : Bool} {p : P} {s t : State}

def cells (s : State) := [s.1,s.2]

theorem toRing (h : Run z p s t) (ho : ordinary p = true) : Runs p (cells s) (cells t) := by
  induction h with
  | both _ _ ia ib =>
    simp [ordinary] at ho
    exact .both (ia ho.1) (ib ho.2)
  | more _ _ ia ib => exact .more (ia ho) (ib ho)
  | turn => exact .turn
  | _ => first | contradiction | constructor

theorem fromRing {u v : List Nat} (h : Runs p u v) :
    ∀ s, u = cells s → ∃ t, v = cells t ∧ Run z p s t := by
  induction h with
  | both _ _ ia ib =>
    intro s he
    obtain ⟨m,hm,ha⟩ := ia s he
    obtain ⟨t,ht,hb⟩ := ib m hm
    exact ⟨t,ht,.both ha hb⟩
  | more _ _ ia ib =>
    rintro ⟨x,y⟩ he
    obtain ⟨m,hm,ha⟩ := ia _ he
    obtain ⟨t,ht,hb⟩ := ib m hm
    simp [cells] at he
    obtain ⟨hx,_⟩ := he
    subst x
    exact ⟨t,ht,.more ha hb⟩
  | nop => intro s he; exact ⟨s,he,.nop⟩
  | _ =>
    rintro ⟨x,y⟩ he
    simp [cells] at he
    obtain ⟨hx,hy⟩ := he
    subst x
    subst_vars
    exact ⟨_,rfl,by constructor⟩

private def asPair : List Nat → Option State
  | [x,y] => some (x,y)
  | _ => none

private theorem pairSpec (hd : depth p = 0) :
    (solve p (cells s)).bind asPair = some t ↔ Run z (loop p) s t := by
  have ho : ordinary p = true := by
    induction p <;> simp_all [depth,ordinary]
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v,h,hv⟩
    obtain ⟨w,rfl,hw⟩ := fromRing (z := z) ((solveSpec hd (by simp [cells])).mp h) s rfl
    change some w = some t at hv
    cases hv
    exact hw
  · intro h
    exact ⟨_,(solveSpec hd (by simp [cells])).mpr (toRing h ho),rfl⟩

private def mixed (z : Bool) : P → State → Option State
  | .seq a b, s => (mixed z a s).bind (mixed z b)
  | .loop b, s => (solve b (cells s)).bind asPair
  | .zero b, s =>
    if z then
      if h : onlyZero b = true then evalZero (zero b) s h else none
    else if s.1 = 0 then mixed z b s else some s
  | .skip, s => some s
  | .inc, (x,y) => some (x+1,y)
  | .dec, (x,y) => some (x-1,y)
  | .swap, (x,y) => some (y,x)

def evalMixed (z : Bool) (p : P) (s : State) (_d : depth p ≤ 1 := by decide) := mixed z p s

theorem evalMixed_spec (hd : depth p ≤ 1) :
    evalMixed z p s hd = some t ↔ Run z p s t := by
  unfold evalMixed
  induction p generalizing s t with
  | loop b => exact pairSpec (by simp [depth] at hd; omega)
  | seq a b ia ib =>
    simp [depth,Nat.max_le] at hd
    rw [mixed,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v,h,g⟩
      exact .both ((ia hd.1).mp h) ((ib hd.2).mp g)
    · intro h
      cases h with
      | both ha hb => exact ⟨_,(ia hd.1).mpr ha,(ib hd.2).mpr hb⟩
  | zero b ih =>
    have hb : depth b = 0 := by simp [depth] at hd; omega
    cases z with
    | true =>
      have ho : onlyZero b = true := by
        suffices ∀ a, depth a = 0 → onlyZero a = true from this b hb
        intro a
        induction a <;> simp_all [depth,onlyZero]
      rw [mixed,ite_eq_left rfl,dite_eq_left ho]
      exact evalCorrect (a := zero b) ho s t
    | false =>
      obtain ⟨x,y⟩ := s
      cases x with
      | zero =>
        simp only [mixed,Bool.false_eq_true,↓reduceIte]
        rw [ih (by omega)]
        constructor
        · exact .once rfl
        · intro h; cases h <;> simp_all
      | succ x =>
        simp [mixed]
        constructor
        · rintro rfl; exact .bypass
        · intro h; cases h; rfl
  | _ =>
    obtain ⟨x,y⟩ := s
    simp only [mixed,Option.some.injEq]
    constructor
    · rintro rfl; constructor
    · intro h; cases h; rfl

end Rings
