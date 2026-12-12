import C4.Symbolic

/-!
# Inductive non-halting proofs

A certificate is a family of patterns. Pattern `i` is a symbolic configuration `P i` (linear in
parameters `x, y`) with a region `x ≥ Mx i, y ≥ My i`. Each pattern has one edge to a pattern `j`
with an affine map `g`: from `P i (x, y)` the machine reaches `P j (g (x, y))`, and `g` maps
region `i` into region `j`. If a real run reaches some pattern inside its region, the machine
moves from pattern to pattern forever, so it never halts.

One pattern with one parameter covers the usual "bouncers"; two parameters cover Pell-like
growth; several patterns cover residue classes (Collatz-like maps).

Reaching `P j (g (x, y))` is shown by replaying a list of moves: single symbolic steps, and loop
accelerations. An acceleration runs `L` symbolic steps from `s + t·D` back to `s + (t+1)·D` on
the region `0 ≤ t < k(x, y)`, which by induction on `t` jumps from `s` to `s + k(x, y)·D` in
`L·k(x, y)` steps.
-/

namespace C4
open Cmd

def outer (Mx My : Int) : Region := ⟨Mx, My, false, 0, 0, 0⟩

theorem outer_mem {Mx My x y : Int} (hx : Mx ≤ x) (hy : My ≤ y) : (outer Mx My).mem x y 0 := by
  simp [Region.mem, outer, hx, hy]

def SConf.noT (s : SConf) : Bool := s.r1.bt == 0 && s.r2.bt == 0 && s.r3.bt == 0 && s.r4.bt == 0

def setT (v : Lin) (d : Int) : Lin := ⟨v.c, v.bx, v.bY, d⟩

abbrev Vec4 := Int × Int × Int × Int

/-- `s + t·D`, for `s` without `t`. -/
def shiftT (s : SConf) (D : Vec4) : SConf :=
  { r1 := setT s.r1 D.1, r2 := setT s.r2 D.2.1, r3 := setT s.r3 D.2.2.1, r4 := setT s.r4 D.2.2.2,
    pos := s.pos }

/-- `s + D`. -/
def addD (s : SConf) (D : Vec4) : SConf :=
  { r1 := s.r1.addc D.1, r2 := s.r2.addc D.2.1, r3 := s.r3.addc D.2.2.1, r4 := s.r4.addc D.2.2.2,
    pos := s.pos }

def jumpLin (v : Lin) (d k0 kx ky : Int) : Lin := ⟨v.c + k0 * d, v.bx + kx * d, v.bY + ky * d, 0⟩

/-- `s + k(x, y)·D`. -/
def jump (s : SConf) (D : Vec4) (k0 kx ky : Int) : SConf :=
  { r1 := jumpLin s.r1 D.1 k0 kx ky, r2 := jumpLin s.r2 D.2.1 k0 kx ky,
    r3 := jumpLin s.r3 D.2.2.1 k0 kx ky, r4 := jumpLin s.r4 D.2.2.2 k0 kx ky, pos := s.pos }

def accelOK (Mx My : Int) (p : List Cmd) (s : SConf) (L : Nat) (D : Vec4) (k0 kx ky : Int) :
    Bool :=
  s.noT && affGe k0 kx ky Mx My 0 &&
  srun ⟨Mx, My, true, k0, kx, ky⟩ p (shiftT s D) L == some (shiftT (addD s D) D)

theorem conc_shiftT_succ (p : List Cmd) (s : SConf) (D : Vec4) (x y t : Int)
    (h : s.noT = true) :
    conc p x y t (shiftT (addD s D) D) = conc p x y (t + 1) (shiftT s D) := by
  simp only [SConf.noT, Bool.and_eq_true, beq_iff_eq] at h
  simp only [conc, shiftT, addD, setT, Lin.eval, Lin.addc, h.1.1.1, h.1.1.2, h.1.2, h.2]
  simp only [Int.mul_add, Int.mul_one]
  congr 1 <;> omega

theorem conc_shiftT_zero (p : List Cmd) (s : SConf) (D : Vec4) (x y : Int) :
    conc p x y 0 (shiftT s D) = conc p x y 0 s := by
  simp [conc, shiftT, setT, Lin.eval]

theorem conc_shiftT_end (p : List Cmd) (s : SConf) (D : Vec4) (x y k0 kx ky : Int)
    (h : s.noT = true) (hk : 0 ≤ k0 + kx * x + ky * y) :
    conc p x y ((k0 + kx * x + ky * y).toNat : Int) (shiftT s D) =
      conc p x y 0 (jump s D k0 kx ky) := by
  simp only [SConf.noT, Bool.and_eq_true, beq_iff_eq] at h
  have e : (((k0 + kx * x + ky * y).toNat : Nat) : Int) = k0 + kx * x + ky * y := by omega
  rw [e]
  simp only [conc, shiftT, jump, jumpLin, setT, Lin.eval, h.1.1.1, h.1.1.2, h.1.2, h.2]
  simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_zero, Int.add_zero]
  congr 1 <;> omega

theorem accel_sound {Mx My : Int} {p : List Cmd} {s : SConf} {L : Nat} {D : Vec4}
    {k0 kx ky : Int} (h : accelOK Mx My p s L D k0 kx ky = true) {x y : Int} (hx : Mx ≤ x)
    (hy : My ≤ y) :
    iter (L * (k0 + kx * x + ky * y).toNat) (conc p x y 0 s) = conc p x y 0 (jump s D k0 kx ky) := by
  simp only [accelOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hnt, hk⟩, hrun⟩ := h
  have hk' : 0 ≤ k0 + kx * x + ky * y := affGe_sound hk hx hy
  have key : ∀ t : Nat, t ≤ (k0 + kx * x + ky * y).toNat →
      iter (L * t) (conc p x y 0 s) = conc p x y (t : Int) (shiftT s D) := by
    intro t
    induction t with
    | zero => intro _; simp [iter, conc_shiftT_zero]
    | succ t ih =>
      intro ht
      have hm : (⟨Mx, My, true, k0, kx, ky⟩ : Region).mem x y (t : Int) := by
        simp [Region.mem]; omega
      have := srun_sound hm L _ _ hrun
      rw [Nat.mul_succ, iter_add, ih (by omega), ← this, conc_shiftT_succ p s D x y _ hnt]
      norm_cast
  rw [key _ (Nat.le_refl _), conc_shiftT_end p s D x y k0 kx ky hnt hk']

inductive Move
  | step
  | accel (L : Nat) (dv : Vec4) (k0 kx ky : Int)
  deriving Repr

def replay (Mx My : Int) (p : List Cmd) : SConf → List Move → Option SConf
  | s, [] => some s
  | s, .step :: ms => (sstep (outer Mx My) p s).bind fun s' => replay Mx My p s' ms
  | s, (.accel L dv k0 kx ky) :: ms =>
    if accelOK Mx My p s L dv k0 kx ky then replay Mx My p (jump s dv k0 kx ky) ms else none

def countSteps : List Move → Nat
  | [] => 0
  | .step :: ms => countSteps ms + 1
  | (.accel ..) :: ms => countSteps ms

theorem replay_sound {Mx My : Int} {p : List Cmd} {x y : Int} (hx : Mx ≤ x) (hy : My ≤ y) :
    ∀ (ms : List Move) (s s' : SConf), replay Mx My p s ms = some s' →
      ∃ n, countSteps ms ≤ n ∧ iter n (conc p x y 0 s) = conc p x y 0 s'
  | [], s, s', h => by simp [replay] at h; subst h; exact ⟨0, by simp [countSteps], rfl⟩
  | .step :: ms, s, s', h => by
    simp only [replay, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨n, hn, hit⟩ := replay_sound hx hy ms s1 s' h2
    refine ⟨1 + n, by simp [countSteps]; omega, ?_⟩
    rw [iter_add]; simp only [iter]
    rw [← sstep_sound (outer_mem hx hy) h1, hit]
  | (.accel L dv k0 kx ky) :: ms, s, s', h => by
    simp only [replay] at h
    split at h
    · rename_i hacc
      obtain ⟨n, hn, hit⟩ := replay_sound hx hy ms _ s' h
      refine ⟨L * (k0 + kx * x + ky * y).toNat + n, by simp [countSteps]; omega, ?_⟩
      rw [iter_add, accel_sound hacc hx hy, hit]
    · simp at h

/-- An affine map of the parameters: `x' = gx.1 + gx.2.1·x + gx.2.2·y`, likewise `y'`. -/
structure AMap where
  gx : Int × Int × Int
  gy : Int × Int × Int
  deriving Repr

def AMap.ax (g : AMap) (x y : Int) : Int := g.gx.1 + g.gx.2.1 * x + g.gx.2.2 * y
def AMap.ay (g : AMap) (x y : Int) : Int := g.gy.1 + g.gy.2.1 * x + g.gy.2.2 * y

/-- `v` with `(x, y)` replaced by `g (x, y)`. -/
def substLin (v : Lin) (g : AMap) : Lin :=
  ⟨v.c + v.bx * g.gx.1 + v.bY * g.gy.1, v.bx * g.gx.2.1 + v.bY * g.gy.2.1,
   v.bx * g.gx.2.2 + v.bY * g.gy.2.2, 0⟩

def subst (P : SConf) (g : AMap) : SConf :=
  { r1 := substLin P.r1 g, r2 := substLin P.r2 g, r3 := substLin P.r3 g, r4 := substLin P.r4 g,
    pos := P.pos }

theorem eval_substLin (v : Lin) (g : AMap) (x y : Int) (h : v.bt = 0) :
    (substLin v g).eval x y 0 = v.eval (g.ax x y) (g.ay x y) 0 := by
  simp only [substLin, Lin.eval, AMap.ax, AMap.ay, h, Int.mul_zero, Int.add_zero, Int.mul_add,
    Int.add_mul, Int.mul_assoc]
  omega

theorem conc_subst (p : List Cmd) (P : SConf) (g : AMap) (x y : Int) (h : P.noT = true) :
    conc p x y 0 (subst P g) = conc p (g.ax x y) (g.ay x y) 0 P := by
  simp only [SConf.noT, Bool.and_eq_true, beq_iff_eq] at h
  simp only [conc, subst]
  rw [eval_substLin _ _ _ _ h.1.1.1, eval_substLin _ _ _ _ h.1.1.2, eval_substLin _ _ _ _ h.1.2,
    eval_substLin _ _ _ _ h.2]

structure Pat where
  P : SConf
  Mx : Int
  My : Int
  next : Nat     -- index of the pattern this one moves to
  g : AMap
  moves : List Move
  deriving Repr

structure Cert where
  pats : List Pat
  start : Nat
  x0 : Int
  y0 : Int
  n0 : Nat
  deriving Repr

/-- `g` maps the box `x ≥ Mx, y ≥ My` into `x ≥ Mx', y ≥ My'`. -/
def mapsInto (g : AMap) (Mx My Mx' My' : Int) : Bool :=
  affGe g.gx.1 g.gx.2.1 g.gx.2.2 Mx My Mx' && affGe g.gy.1 g.gy.2.1 g.gy.2.2 Mx My My'

def checkPat (p : List Cmd) (pats : List Pat) (q : Pat) : Bool :=
  match pats[q.next]? with
  | none => false
  | some r =>
    q.P.noT && r.P.noT && !(zipAt p q.P.pos).1.isEmpty && decide (1 ≤ countSteps q.moves) &&
    mapsInto q.g q.Mx q.My r.Mx r.My &&
    replay q.Mx q.My p q.P q.moves == some (subst r.P q.g)

def checkCert (p : List Cmd) (c : Cert) : Bool :=
  c.pats.all (checkPat p c.pats) &&
  match c.pats[c.start]? with
  | none => false
  | some q => decide (q.Mx ≤ c.x0) && decide (q.My ≤ c.y0) && iter c.n0 (init p) == conc p c.x0 c.y0 0 q.P

theorem checkCert_sound {p : List Cmd} {c : Cert} (h : checkCert p c = true) :
    ∀ k, ¬ halted (iter k (init p)) := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hall, hst⟩ := h
  -- every visited pattern is followed by another, at least one step later
  have visit : ∀ m : Nat, ∃ q ∈ c.pats, ∃ x y N, q.Mx ≤ x ∧ q.My ≤ y ∧ m ≤ N ∧
      iter N (init p) = conc p x y 0 q.P := by
    intro m
    induction m with
    | zero =>
      split at hst
      · simp at hst
      · rename_i q hq
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
        exact ⟨q, List.mem_of_getElem? hq, c.x0, c.y0, c.n0, hst.1.1, hst.1.2, Nat.zero_le _, hst.2⟩
    | succ m ih =>
      obtain ⟨q, hqm, x, y, N, hx, hy, hN, hit⟩ := ih
      have hq := hall q hqm
      unfold checkPat at hq
      split at hq
      · simp at hq
      · rename_i r hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hq
        obtain ⟨⟨⟨⟨⟨hnt, hnt'⟩, _⟩, _⟩, hmap⟩, hrep⟩ := hq
        obtain ⟨n, hn, hrun⟩ := replay_sound hx hy q.moves q.P _ hrep
        simp only [mapsInto, Bool.and_eq_true] at hmap
        refine ⟨r, List.mem_of_getElem? hr, q.g.ax x y, q.g.ay x y, N + n,
          affGe_sound hmap.1 hx hy, affGe_sound hmap.2 hx hy, by omega, ?_⟩
        rw [iter_add, hit, hrun, conc_subst p r.P q.g x y hnt']
  intro k hk
  obtain ⟨q, hqm, x, y, N, _, _, hN, hit⟩ := visit k
  have hq := hall q hqm
  unfold checkPat at hq
  split at hq
  · simp at hq
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hq
    have hne := hq.1.1.1.2
    have := halted_mono hN hk
    rw [hit] at this
    exact hne this

end C4
