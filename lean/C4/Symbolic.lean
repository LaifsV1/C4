import C4.Abstract

/-!
# Symbolic execution

Counters become linear forms `c + bx·x + bY·y + bt·t` in three integer parameters. A `Region` says
which `(x, y, t)` are allowed: `x ≥ Mx`, `y ≥ My` and `t = 0`, or (for accelerating a loop) also
`0 ≤ t < k0 + kx·x + ky·y`. A symbolic step is taken only when every loop test has the same outcome on
the whole region, and then it agrees with the real step at every point (`sstep_sound`).
-/

namespace C4
open Cmd

structure Lin where
  c : Int
  bx : Int
  bY : Int
  bt : Int
  deriving DecidableEq, Repr, Inhabited

namespace Lin
def eval (v : Lin) (x y t : Int) : Int := v.c + v.bx * x + v.bY * y + v.bt * t
def zero : Lin := ⟨0, 0, 0, 0⟩
def addc (v : Lin) (n : Int) : Lin := ⟨v.c + n, v.bx, v.bY, v.bt⟩
@[simp] theorem eval_addc (v : Lin) (n x y t : Int) : (v.addc n).eval x y t = v.eval x y t + n := by
  simp [eval, addc]; omega
@[simp] theorem eval_zero (x y t : Int) : zero.eval x y t = 0 := by simp [eval, zero]
end Lin

structure Region where
  Mx : Int
  My : Int
  acc : Bool
  k0 : Int
  kx : Int
  ky : Int
  deriving Repr

def Region.mem (R : Region) (x y t : Int) : Prop :=
  R.Mx ≤ x ∧ R.My ≤ y ∧ (if R.acc then 0 ≤ t ∧ t + 1 ≤ R.k0 + R.kx * x + R.ky * y else t = 0)

/-- `lo ≤ c + bx·x + bY·y` for all `x ≥ Mx`, `y ≥ My`. -/
def affGe (c bx bY Mx My lo : Int) : Bool :=
  decide (0 ≤ bx) && decide (0 ≤ bY) && decide (lo ≤ c + bx * Mx + bY * My)

theorem affGe_sound {c bx bY Mx My lo x y : Int} (h : affGe c bx bY Mx My lo = true)
    (hx : Mx ≤ x) (hy : My ≤ y) : lo ≤ c + bx * x + bY * y := by
  simp only [affGe, Bool.and_eq_true, decide_eq_true_eq] at h
  have : bx * Mx ≤ bx * x := Int.mul_le_mul_of_nonneg_left hx h.1.1
  have : bY * My ≤ bY * y := Int.mul_le_mul_of_nonneg_left hy h.1.2
  omega

/-- `lo ≤ v` on the whole region (by linearity in `t`, checking both ends suffices). -/
def Region.geB (R : Region) (v : Lin) (lo : Int) : Bool :=
  affGe v.c v.bx v.bY R.Mx R.My lo &&
  (if R.acc then affGe (v.c + v.bt * (R.k0 - 1)) (v.bx + v.bt * R.kx) (v.bY + v.bt * R.ky)
    R.Mx R.My lo else true)

theorem Region.geB_sound {R : Region} {v : Lin} {lo x y t : Int} (hm : R.mem x y t)
    (h : R.geB v lo = true) : lo ≤ v.eval x y t := by
  obtain ⟨hx, hy, ht⟩ := hm
  simp only [Region.geB, Bool.and_eq_true] at h
  have h1 := affGe_sound h.1 hx hy
  unfold Lin.eval
  cases hacc : R.acc
  · simp [hacc] at ht; subst ht; simp; omega
  · simp [hacc] at ht h
    have h2 := affGe_sound h.2 hx hy
    by_cases hb : 0 ≤ v.bt
    · have : 0 ≤ v.bt * t := Int.mul_nonneg hb ht.1
      omega
    · have hle : t ≤ R.k0 + R.kx * x + R.ky * y - 1 := by omega
      have : v.bt * (R.k0 + R.kx * x + R.ky * y - 1) ≤ v.bt * t :=
        Int.mul_le_mul_of_nonpos_left (by omega) hle
      have e : v.bt * (R.k0 + R.kx * x + R.ky * y - 1)
          = v.bt * (R.k0 - 1) + (v.bt * R.kx) * x + (v.bt * R.ky) * y := by
        simp only [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_assoc]; omega
      have e2 : (v.bx + v.bt * R.kx) * x = v.bx * x + (v.bt * R.kx) * x := Int.add_mul _ _ _
      have e3 : (v.bY + v.bt * R.ky) * y = v.bY * y + (v.bt * R.ky) * y := Int.add_mul _ _ _
      omega

structure SConf where
  r1 : Lin
  r2 : Lin
  r3 : Lin
  r4 : Lin
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The concrete configuration at parameters `(x, y, t)`. -/
def conc (p : List Cmd) (x y t : Int) (s : SConf) : Config :=
  { r1 := (s.r1.eval x y t).toNat, r2 := (s.r2.eval x y t).toNat, r3 := (s.r3.eval x y t).toNat,
    r4 := (s.r4.eval x y t).toNat, new := (zipAt p s.pos).1, old := (zipAt p s.pos).2,
    input := [], output := [] }

theorem zipAt_inv (p : List Cmd) (pos : Nat) : (zipAt p pos).2.reverse ++ (zipAt p pos).1 = p := by
  simp [zipAt]

theorem zip_eq {p n o : List Cmd} (h : o.reverse ++ n = p) : zipAt p o.length = (n, o) := by
  subst h; simp [zipAt]

theorem zipAt_len {p : List Cmd} {pos : Nat} {y : Cmd} {rest : List Cmd}
    (h : (zipAt p pos).1 = y :: rest) : (zipAt p pos).2.length = pos := by
  simp only [zipAt, List.length_reverse, List.length_take] at h ⊢
  have : pos < p.length := by
    rcases Nat.lt_or_ge pos p.length with hlt | hge
    · exact hlt
    · rw [List.drop_eq_nil_of_le hge] at h; exact absurd h (by simp)
  omega

theorem zipAt_succ {p : List Cmd} {pos : Nat} {y : Cmd} {rest : List Cmd}
    (h : (zipAt p pos).1 = y :: rest) : zipAt p (pos + 1) = (rest, y :: (zipAt p pos).2) := by
  have hl := zipAt_len h
  have hi := zipAt_inv p pos
  rw [h] at hi
  have := zip_eq (p := p) (n := rest) (o := y :: (zipAt p pos).2) (by simpa using hi)
  simpa [hl] using this

def Region.nonneg (R : Region) (s : SConf) : Bool :=
  R.geB s.r1 0 && R.geB s.r2 0 && R.geB s.r3 0 && R.geB s.r4 0

/-- One symbolic step; `none` if some test isn't uniform on the region. -/
def sstep (R : Region) (p : List Cmd) (s : SConf) : Option SConf :=
  if !R.nonneg s then none else
  match (zipAt p s.pos).1 with
  | I :: _ => some { s with r1 := s.r1.addc 1, pos := s.pos + 1 }
  | D :: _ =>
    if s.r1 = Lin.zero then some { s with pos := s.pos + 1 }
    else if R.geB s.r1 1 then some { s with r1 := s.r1.addc (-1), pos := s.pos + 1 } else none
  | N :: _ => some { r1 := s.r2, r2 := s.r3, r3 := s.r4, r4 := s.r1, pos := s.pos + 1 }
  | T :: new' =>
    if s.r1 = Lin.zero then some { s with pos := (seek J 0 new' (T :: (zipAt p s.pos).2)).2.length }
    else if R.geB s.r1 1 then some { s with pos := s.pos + 1 } else none
  | J :: _ =>
    if s.r1 = Lin.zero then some { s with pos := s.pos + 1 }
    else if R.geB s.r1 1 then
      some { s with pos := (seek T 0 (zipAt p s.pos).2 (zipAt p s.pos).1).1.length }
    else none
  | _ => none

theorem sstep_sound {R : Region} {p : List Cmd} {s s' : SConf} {x y t : Int} (hm : R.mem x y t)
    (h : sstep R p s = some s') : conc p x y t s' = step (conc p x y t s) := by
  unfold sstep at h
  by_cases hnn : R.nonneg s = true
  · simp only [hnn, Bool.not_true, Bool.false_eq_true, ite_false] at h
    simp only [Region.nonneg, Bool.and_eq_true] at hnn
    have n1 := R.geB_sound hm hnn.1.1.1
    have n2 := R.geB_sound hm hnn.1.1.2
    have n3 := R.geB_sound hm hnn.1.2
    have n4 := R.geB_sound hm hnn.2
    have hinv := zipAt_inv p s.pos
    generalize hz : (zipAt p s.pos) = z at h hinv
    obtain ⟨new, old⟩ := z
    simp only at h hinv
    have hz1 : (zipAt p s.pos).1 = new := by rw [hz]
    have hz2 : (zipAt p s.pos).2 = old := by rw [hz]
    match new, h, hz1 with
    | I :: rest, h, hz1 =>
      simp at h; subst h
      simp [conc, step, inc, zipAt_succ hz1, hz1, hz2]; omega
    | D :: rest, h, hz1 =>
      by_cases h0 : s.r1 = Lin.zero
      · simp [h0] at h; subst h
        simp [conc, step, dec, zipAt_succ hz1, hz1, hz2, h0]
      · by_cases h1 : R.geB s.r1 1 = true
        · simp [h0, h1] at h; subst h
          have := R.geB_sound hm h1
          simp [conc, step, dec, zipAt_succ hz1, hz1, hz2]; omega
        · simp [h0, h1] at h
    | N :: rest, h, hz1 =>
      simp at h; subst h
      simp [conc, step, zipAt_succ hz1, hz1, hz2]
    | T :: rest, h, hz1 =>
      by_cases h0 : s.r1 = Lin.zero
      · simp [h0, hz2] at h; subst h
        have hs := seek_fwd J 0 rest (T :: old)
        have e := zip_eq (p := p) (n := (seek J 0 rest (T :: old)).1)
          (o := (seek J 0 rest (T :: old)).2) (by rw [hs]; simpa using hinv)
        simp [conc, step, hz1, hz2, h0, e]
      · by_cases h1 : R.geB s.r1 1 = true
        · simp [h0, h1] at h; subst h
          have := R.geB_sound hm h1
          have hpos : (s.r1.eval x y t).toNat ≠ 0 := by omega
          simp [conc, step, zipAt_succ hz1, hz1, hz2, hpos]
        · simp [h0, h1] at h
    | J :: rest, h, hz1 =>
      by_cases h0 : s.r1 = Lin.zero
      · simp [h0] at h; subst h
        simp [conc, step, zipAt_succ hz1, hz1, hz2, h0]
      · by_cases h1 : R.geB s.r1 1 = true
        · simp [h0, h1, hz1, hz2] at h; subst h
          have := R.geB_sound hm h1
          have hpos : (s.r1.eval x y t).toNat ≠ 0 := by omega
          have hs := seek_bwd T 0 old (J :: rest)
          have e := zip_eq (p := p) (n := (seek T 0 old (J :: rest)).2)
            (o := (seek T 0 old (J :: rest)).1) (by rw [hs]; exact hinv)
          simp [conc, step, hz1, hz2, hpos, e]
        · simp [h0, h1] at h
    | [], h, _ => simp at h
    | Out :: _, h, _ => simp at h
    | In :: _, h, _ => simp at h
  · simp [hnn] at h

/-- `L` symbolic steps. -/
def srun (R : Region) (p : List Cmd) : SConf → Nat → Option SConf
  | s, 0 => some s
  | s, L + 1 => (sstep R p s).bind fun s' => srun R p s' L

theorem srun_sound {R : Region} {p : List Cmd} {x y t : Int} (hm : R.mem x y t) :
    ∀ (L : Nat) (s s' : SConf), srun R p s L = some s' → conc p x y t s' = iter L (conc p x y t s)
  | 0, s, s', h => by simp [srun] at h; subst h; rfl
  | L + 1, s, s', h => by
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    rw [srun_sound hm L s1 s' h2, sstep_sound hm h1]; rfl

end C4
