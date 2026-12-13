import C4.Basic
import Std.Data.HashMap

/-!
# Shifted cycles: a cheap non-halting check

If the run reaches configuration `c` and, `L` steps later, `c` with counters increased by `δ`
(the same program position), and on the way no counter that grows is ever tested or decremented
at 0, then the same `L` steps repeat forever with the counters growing by `δ` each time.
`δ = 0` is an exact cycle.

Counters are positional and `>` rotates them, so the shift rotates along with them.
-/

namespace C4
open Cmd

abbrev Shift := Nat × Nat × Nat × Nat

def addS (c : Config) (d : Shift) : Config :=
  { c with r1 := c.r1 + d.1, r2 := c.r2 + d.2.1, r3 := c.r3 + d.2.2.1, r4 := c.r4 + d.2.2.2 }

def rotS (d : Shift) : Shift := (d.2.1, d.2.2.1, d.2.2.2, d.1)

def mulS (m : Nat) (d : Shift) : Shift := (m * d.1, m * d.2.1, m * d.2.2.1, m * d.2.2.2)

/-- The shift after one step: `>` rotates it. -/
def nextS (c : Config) (d : Shift) : Shift :=
  match c.new with
  | N :: _ => rotS d
  | _ => d

def okCmd (c : Config) : Bool :=
  match c.new with
  | [] | Out :: _ | In :: _ => false
  | _ => true

/-- One step is safe to shift: a growing current counter is not 0, and no I/O. -/
def safeS (c : Config) (d : Shift) : Bool := okCmd c && (d.1 == 0 || c.r1 != 0)

theorem step_addS {c : Config} {d : Shift} (h : safeS c d = true) :
    step (addS c d) = addS (step c) (nextS c d) := by
  unfold safeS okCmd at h
  unfold step nextS addS
  match hn : c.new with
  | [] => simp [hn] at h
  | Out :: _ => simp [hn] at h
  | In :: _ => simp [hn] at h
  | I :: _ => simp [hn, inc]; try omega
  | D :: _ =>
    simp only [hn, Bool.true_and, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    simp [hn, dec]; try omega
  | N :: _ => simp [hn, rotS]; try omega
  | T :: _ =>
    simp only [hn, Bool.true_and, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    by_cases hz : c.r1 = 0
    · have : d.1 = 0 := by omega
      simp [hn, hz, this]
    · have : ¬ c.r1 + d.1 = 0 := by omega
      simp [hn, hz, this]
  | J :: _ =>
    simp only [hn, Bool.true_and, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    by_cases hz : c.r1 = 0
    · have : d.1 = 0 := by omega
      simp [hn, hz, this]
    · have : ¬ c.r1 + d.1 = 0 := by omega
      simp [hn, hz, this]

theorem safeS_mul {c : Config} {d : Shift} (h : safeS c d = true) (m : Nat) :
    safeS c (mulS m d) = true := by
  simp only [safeS, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, mulS] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | h2
  · left; simp [h2]
  · right; exact h2

theorem nextS_mul (c : Config) (d : Shift) (m : Nat) : nextS c (mulS m d) = mulS m (nextS c d) := by
  unfold nextS; split <;> simp [rotS, mulS]

/-- Run `L` steps from `c`, checking safety; return the end configuration and the final shift. -/
def segOK : Nat → Config → Shift → Option (Config × Shift)
  | 0, c, d => some (c, d)
  | L + 1, c, d => if safeS c d then segOK L (step c) (nextS c d) else none

theorem segOK_sound : ∀ (L : Nat) (c : Config) (d : Shift) (e : Config) (d' : Shift),
    segOK L c d = some (e, d') → ∀ m, iter L (addS c (mulS m d)) = addS e (mulS m d') ∧
      (∀ j < L, ¬ halted (iter j c))
  | 0, c, d, e, d', h, m => by
    simp [segOK] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | L + 1, c, d, e, d', h, m => by
    simp only [segOK] at h
    split at h
    · rename_i hs
      obtain ⟨ih1, ih2⟩ := segOK_sound L (step c) (nextS c d) e d' h m
      refine ⟨?_, ?_⟩
      · show iter L (step (addS c (mulS m d))) = _
        rw [step_addS (safeS_mul hs m), nextS_mul]; exact ih1
      · intro j hj
        cases j with
        | zero =>
          unfold safeS okCmd at hs; simp only [iter, halted]
          intro hn; simp [hn] at hs
        | succ j => exact ih2 j (by omega)
    · simp at h

theorem addS_mulS_add (c : Config) (d : Shift) (m : Nat) :
    addS (addS c d) (mulS m d) = addS c (mulS (m + 1) d) := by
  simp [addS, mulS, Nat.add_mul]; omega

theorem addS_zero (c : Config) (d : Shift) : addS c (mulS 0 d) = c := by simp [addS, mulS]

/-- The trusted check: from `t1` steps, `L > 0` more steps shift the counters by `δ` and the
final shift is `δ` again. -/
def cycleOK (p : List Cmd) (t1 L : Nat) (d : Shift) : Bool :=
  let c1 := iter t1 (init p)
  decide (0 < L) &&
  match segOK L c1 d with
  | some (e, d') => e == addS c1 d && d' == d
  | none => false

theorem cycleOK_sound {p : List Cmd} {t1 L : Nat} {d : Shift} (h : cycleOK p t1 L d = true) :
    ∀ k, ¬ halted (iter k (init p)) := by
  simp only [cycleOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hL, h⟩ := h
  split at h
  · rename_i e d' hseg
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨he, hd⟩ := h
    rw [hd] at hseg
    -- after m rounds the configuration is the start shifted by m·δ
    have round : ∀ m, iter (m * L) (iter t1 (init p)) = addS (iter t1 (init p)) (mulS m d) := by
      intro m
      induction m with
      | zero => simp [iter, addS_zero]
      | succ m ih =>
        rw [Nat.succ_mul, iter_add, ih, (segOK_sound L _ d e d hseg m).1, he, addS_mulS_add]
    have hc1 : ¬ halted (iter t1 (init p)) := (segOK_sound L _ d e d hseg 0).2 0 hL
    intro k hk
    have hle : k ≤ t1 + k * L := by
      have := Nat.le_mul_of_pos_right k hL
      omega
    have h1 := halted_mono hle hk
    rw [iter_add, round] at h1
    exact hc1 h1
  · simp at h

end C4

namespace C4
open Cmd

def rotN : Nat → Shift → Shift
  | 0, d => d
  | k + 1, d => rotN k (rotS d)

/-- Unverified search for a shifted cycle: compare each visit to a `[` with the previous visit
and with a checkpoint (visits 1, 2, 4, 8, …) at the same position. -/
def findCycle (p : List Cmd) (lim : Nat) : Option (Nat × Nat × Shift) := Id.run do
  let mut c := init p
  let mut rot := 0
  let mut last : Std.HashMap Nat (Nat × Config × Nat) := {}
  let mut chk : Std.HashMap Nat (Nat × Config × Nat) := {}
  let mut cnt : Std.HashMap Nat Nat := {}
  let mut tries := 0
  for t in List.range lim do
    match c.new with
    | [] => return none
    | cmd :: _ =>
      if cmd == T then
        let pos := c.old.length
        for snap in [last.get? pos, chk.get? pos] do
          match snap with
          | some (t1, c1, r1) =>
            if c.r1 ≥ c1.r1 && c.r2 ≥ c1.r2 && c.r3 ≥ c1.r3 && c.r4 ≥ c1.r4 && tries < 40 then
              let d : Shift := (c.r1 - c1.r1, c.r2 - c1.r2, c.r3 - c1.r3, c.r4 - c1.r4)
              if rotN ((rot - r1) % 4) d == d then
                tries := tries + 1
                if cycleOK p t1 (t - t1) d then return some (t1, t - t1, d)
          | none => pure ()
        let k := cnt.getD pos 0 + 1
        cnt := cnt.insert pos k
        last := last.insert pos (t, c, rot)
        if k &&& (k - 1) == 0 then chk := chk.insert pos (t, c, rot)
      if cmd == N then rot := rot + 1
      c := step c
  return none

def cycle (p : List Cmd) (lim : Nat) : Bool :=
  match findCycle p lim with
  | some (t1, L, d) => cycleOK p t1 L d
  | none => false

theorem cycle_sound {p : List Cmd} {lim : Nat} (h : cycle p lim = true) :
    ∀ k, ¬ halted (iter k (init p)) := by
  unfold cycle at h
  split at h
  · exact cycleOK_sound h
  · simp at h

end C4
