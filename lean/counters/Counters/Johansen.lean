import Counters.RingBig
import Mathlib.Tactic.Ring

/-!
# Johansen's three-cell construction, on a ring of `k ≥ 3` counters

A table `tbl` of triples `(a, b, c)`, with `m = tbl.length`, defines the map
`n ↦ a * (n / m) + b`, where `(a, b, c) = tbl[n % m]`; `c = 0` means stop.
`core tbl` iterates this map using three cells X0, X1, X2 of the ring; the other
`k - 3` cells stay 0. `<` is written as `k - 1` steps of `>`.
-/

namespace Counters

variable (k : Nat)

def Zs : List Nat := List.replicate (k - 3) 0

/-- The ring with cells `x, y, z` (and zeros), the pointer at X0, X1 or X2. -/
def V0 (x y z : Nat) : List Nat := x :: y :: z :: Zs k
def V1 (x y z : Nat) : List Nat := y :: z :: Zs k ++ [x]
def V2 (x y z : Nat) : List Nat := z :: Zs k ++ [x, y]

def incs : Nat → Prog
  | 0 => .nil
  | n + 1 => .inc (incs n)

def decs : Nat → Prog
  | 0 => .nil
  | n + 1 => .dec (decs n)

def sws : Nat → Prog
  | 0 => .nil
  | n + 1 => .swap (sws n)

def Rt : Prog := .swap .nil
def Lt : Prog := sws (k - 1)

def lp (b : Prog) : Prog := .loop b .nil

infixr:60 " ⬝ " => Prog.app

/-- The chain `S_i … S_m` for the remaining rows of the table. -/
def Sch : List (Nat × Nat × Nat) → Prog
  | [] => incs 2 ⬝ Lt k ⬝ Lt k ⬝ lp (decs 1 ⬝ Rt ⬝ incs 1 ⬝ Lt k)
  | (a, b, c) :: tl =>
    lp (decs 1 ⬝ Lt k ⬝ incs a ⬝ Rt) ⬝ incs c ⬝ Lt k ⬝ incs b ⬝ Lt k ⬝
      lp (decs 1 ⬝ Rt ⬝ decs b ⬝ lp (decs a ⬝ Rt ⬝ incs 1 ⬝ Lt k) ⬝ Rt ⬝ decs c ⬝ Sch tl)

/-- The body of the outer loop. -/
def body (tbl : List (Nat × Nat × Nat)) : Prog :=
  decs 1 ⬝ Sch k tbl ⬝ Rt ⬝ lp (decs 1 ⬝ Lt k ⬝ incs 1 ⬝ Rt) ⬝ Rt

/-! ## Basic moves -/

theorem incs_exec (n x : Nat) (r : List Nat) : ExecR (incs n) (x :: r) ((x + n) :: r) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih => exact .inc (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (x + 1))

theorem decs_exec (n x : Nat) (r : List Nat) : ExecR (decs n) (x :: r) ((x - n) :: r) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih => exact .dec (by simpa [Nat.sub_sub, Nat.add_comm 1 n] using ih (x - 1))

theorem sws_exec (n : Nat) (l : List Nat) : ExecR (sws n) l (rot1^[n] l) := by
  induction n generalizing l with
  | zero => exact .nil _
  | succ n ih => exact .swap (by simpa using ih (rot1 l))

theorem rot1_iter_append : ∀ (l m : List Nat), rot1^[l.length] (l ++ m) = m ++ l
  | [], m => by simp
  | a :: l, m => by
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.cons_append, rot1]
    rw [List.append_assoc, rot1_iter_append l (m ++ [a])]; simp

variable {k}

theorem Rt01 (hk : 3 ≤ k) (x y z) : ExecR Rt (V0 k x y z) (V1 k x y z) := .swap (by simp [rot1, V0, V1]; exact .nil _)
theorem Rt12 (hk : 3 ≤ k) (x y z) : ExecR Rt (V1 k x y z) (V2 k x y z) := .swap (by simp [rot1, V1, V2]; exact .nil _)

theorem len_Zs (hk : 3 ≤ k) : (y :: z :: Zs k).length = k - 1 := by simp [Zs]; omega

theorem Lt10 (hk : 3 ≤ k) (x y z) : ExecR (Lt k) (V1 k x y z) (V0 k x y z) := by
  have e : rot1^[k - 1] (V1 k x y z) = V0 k x y z := by
    rw [← len_Zs (y := y) (z := z) hk, V1, rot1_iter_append]; rfl
  exact e ▸ sws_exec (k - 1) _

theorem Lt21 (hk : 3 ≤ k) (x y z) : ExecR (Lt k) (V2 k x y z) (V1 k x y z) := by
  have hl : (z :: Zs k ++ [x]).length = k - 1 := by simp [Zs]; omega
  have e : rot1^[k - 1] (V2 k x y z) = V1 k x y z := by
    rw [← hl, V2, show z :: Zs k ++ [x, y] = (z :: Zs k ++ [x]) ++ [y] by simp, rot1_iter_append]
    simp [V1]
  exact e ▸ sws_exec (k - 1) _

theorem incs_V0 (n x y z) : ExecR (incs n) (V0 k x y z) (V0 k (x + n) y z) := incs_exec _ _ _
theorem incs_V1 (n x y z) : ExecR (incs n) (V1 k x y z) (V1 k x (y + n) z) := incs_exec _ _ _
theorem incs_V2 (n x y z) : ExecR (incs n) (V2 k x y z) (V2 k x y (z + n)) := incs_exec _ _ _
theorem decs_V0 (n x y z) : ExecR (decs n) (V0 k x y z) (V0 k (x - n) y z) := decs_exec _ _ _
theorem decs_V1 (n x y z) : ExecR (decs n) (V1 k x y z) (V1 k x (y - n) z) := decs_exec _ _ _
theorem decs_V2 (n x y z) : ExecR (decs n) (V2 k x y z) (V2 k x y (z - n)) := decs_exec _ _ _

@[simp] theorem head_V0 (x y z) : (V0 k x y z).headD 0 = x := rfl
@[simp] theorem head_V1 (x y z) : (V1 k x y z).headD 0 = y := rfl
@[simp] theorem head_V2 (x y z) : (V2 k x y z).headD 0 = z := rfl

/-! ## The loops -/

/-- `[-<a+>]` at X2: add `a` times X2 to X1. -/
theorem mulX2 (hk : 3 ≤ k) (a x y : Nat) : ∀ v,
    ExecR (lp (decs 1 ⬝ Lt k ⬝ incs a ⬝ Rt)) (V2 k x y v) (V2 k x (y + a * v) 0) := by
  intro v
  induction v generalizing y with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact ExecR.loop_zero (head_V2 x y 0)
  | succ v ih =>
    have h := ih (y + a)
    rw [show y + a + a * v = y + a * (v + 1) by ring] at h
    exact ExecR.loop_step (by rw [head_V2]; omega) ((decs_V2 1 _ _ _).app ((Lt21 hk _ _ _).app
      ((incs_V1 a _ _ _).app (Rt12 hk _ _ _)))) h

/-- `[-<+>]` at X1: add X1 to X0. -/
theorem addX1 (hk : 3 ≤ k) (x z : Nat) : ∀ y,
    ExecR (lp (decs 1 ⬝ Lt k ⬝ incs 1 ⬝ Rt)) (V1 k x y z) (V1 k (x + y) 0 z) := by
  intro y
  induction y generalizing x with
  | zero => rw [Nat.add_zero]; exact ExecR.loop_zero (head_V1 x 0 z)
  | succ y ih =>
    have h := ih (x + 1)
    rw [show x + 1 + y = x + (y + 1) by omega] at h
    exact ExecR.loop_step (by rw [head_V1]; omega) ((decs_V1 1 _ _ _).app ((Lt10 hk _ _ _).app
      ((incs_V0 1 _ _ _).app (Rt01 hk _ _ _)))) h

/-- `[->+<]` at X0: add X0 to X1. -/
theorem addX0 (hk : 3 ≤ k) (y z : Nat) : ∀ x,
    ExecR (lp (decs 1 ⬝ Rt ⬝ incs 1 ⬝ Lt k)) (V0 k x y z) (V0 k 0 (y + x) z) := by
  intro x
  induction x generalizing y with
  | zero => rw [Nat.add_zero]; exact ExecR.loop_zero (head_V0 0 y z)
  | succ x ih =>
    have h := ih (y + 1)
    rw [show y + 1 + x = y + (x + 1) by omega] at h
    exact ExecR.loop_step (by rw [head_V0]; omega) ((decs_V0 1 _ _ _).app ((Rt01 hk _ _ _).app
      ((incs_V1 1 _ _ _).app (Lt10 hk _ _ _)))) h

/-- `[a- >+<]` at X1: divide X1 by `a` into X2. -/
theorem divX1 (hk : 3 ≤ k) (a : Nat) (ha : 1 ≤ a) (x : Nat) : ∀ v z,
    ExecR (lp (decs a ⬝ Rt ⬝ incs 1 ⬝ Lt k)) (V1 k x (a * v) z) (V1 k x 0 (z + v)) := by
  intro v
  induction v with
  | zero => intro z; rw [Nat.mul_zero, Nat.add_zero]; exact ExecR.loop_zero (head_V1 x 0 z)
  | succ v ih =>
    intro z
    have h0 := (decs_V1 a x (a * (v + 1)) z).app ((Rt12 hk _ _ _).app
      ((incs_V2 1 _ _ _).app (Lt21 hk _ _ _)))
    rw [show a * (v + 1) - a = a * v by rw [Nat.mul_succ]; omega] at h0
    have h := ih (z + 1)
    rw [show z + 1 + v = z + (v + 1) by omega] at h
    exact ExecR.loop_step (by rw [head_V1, Nat.mul_succ]; omega) h0 h

/-! ## The chain and the outer loop -/

theorem Sch_exec (hk : 3 ≤ k) : ∀ (tbl : List (Nat × Nat × Nat)), (∀ e ∈ tbl, 1 ≤ e.1) →
    ∀ R v, ExecR (Sch k tbl) (V2 k R 0 v)
      (if h : R < tbl.length then V0 k 0 (tbl[R].1 * v + tbl[R].2.1) tbl[R].2.2
       else V0 k 0 (R - tbl.length) (v + 2))
  | [], _, R, v => by
    simp only [Sch, List.length_nil, Nat.not_lt_zero, dite_false, Nat.sub_zero]
    exact (incs_V2 2 _ _ _).app ((Lt21 hk _ _ _).app ((Lt10 hk _ _ _).app
      (by simpa using addX0 hk 0 (v + 2) R)))
  | (a, b, c) :: tl, hpos, R, v => by
    have ha : 1 ≤ a := hpos _ (List.mem_cons_self ..)
    have ih := Sch_exec hk tl (fun e he => hpos e (List.mem_cons_of_mem _ he))
    -- the inner loop at X0, from `V0 R (a v + b) c`
    have hloop : ExecR (lp (decs 1 ⬝ Rt ⬝ decs b ⬝ lp (decs a ⬝ Rt ⬝ incs 1 ⬝ Lt k) ⬝ Rt ⬝ decs c ⬝ Sch k tl))
        (V0 k R (a * v + b) c)
        (if h : R < ((a, b, c) :: tl).length then
          V0 k 0 (((a, b, c) :: tl)[R].1 * v + ((a, b, c) :: tl)[R].2.1) ((a, b, c) :: tl)[R].2.2
         else V0 k 0 (R - ((a, b, c) :: tl).length) (v + 2)) := by
      cases R with
      | zero =>
        simp only [List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
        exact ExecR.loop_zero (head_V0 _ _ _)
      | succ r =>
        have h1 := decs_V1 (k := k) b r (a * v + b) c
        rw [show a * v + b - b = a * v by omega] at h1
        have h2 := decs_V2 (k := k) c r 0 (c + v)
        rw [show c + v - c = v by omega] at h2
        have hb := (decs_V0 1 (r + 1) (a * v + b) c).app ((Rt01 hk _ _ _).app (h1.app
          ((divX1 hk a ha r v c).app ((Rt12 hk _ _ _).app (h2.app (ih r v))))))
        refine ExecR.loop_step (by rw [head_V0]; omega) hb ?_
        by_cases hr : r < tl.length
        · simp only [hr, dite_true] at hb ⊢
          simp only [List.length_cons, Nat.add_lt_add_iff_right, hr, dite_true,
            List.getElem_cons_succ]
          exact ExecR.loop_zero (head_V0 _ _ _)
        · simp only [hr, dite_false] at hb ⊢
          simp only [List.length_cons, Nat.add_lt_add_iff_right, hr, dite_false,
            Nat.add_sub_add_right]
          exact ExecR.loop_zero (head_V0 _ _ _)
    simp only [Sch]
    exact (mulX2 hk a R 0 v).app ((incs_V2 c _ _ _).app ((Lt21 hk _ _ _).app
      ((incs_V1 b _ _ _).app ((Lt10 hk _ _ _).app (by simpa using hloop)))))

end Counters

namespace Counters

variable {k : Nat}

theorem body_exec (hk : 3 ≤ k) (tbl : List (Nat × Nat × Nat)) (hpos : ∀ e ∈ tbl, 1 ≤ e.1) (R v : Nat) :
    ExecR (body k tbl) (V2 k R 0 (v + 1))
      (if h : R < tbl.length then V2 k (tbl[R].1 * v + tbl[R].2.1) 0 tbl[R].2.2
       else V2 k (R - tbl.length) 0 (v + 2)) := by
  have hS := Sch_exec hk tbl hpos R v
  have hd := decs_V2 (k := k) 1 R 0 (v + 1)
  simp only [Nat.add_sub_cancel] at hd
  by_cases h : R < tbl.length
  · simp only [h, dite_true] at hS ⊢
    exact hd.app (hS.app ((Rt01 hk _ _ _).app (by simpa using (addX1 hk 0 _ _).app (Rt12 hk _ _ _))))
  · simp only [h, dite_false] at hS ⊢
    exact hd.app (hS.app ((Rt01 hk _ _ _).app (by simpa using (addX1 hk 0 _ _).app (Rt12 hk _ _ _))))

end Counters
