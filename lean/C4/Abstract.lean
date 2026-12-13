import C4.Zipper
import Std.Data.HashSet

/-!
# Abstract interpretation: a sound non-halting checker

Each counter is abstracted to `0, 1, …, K` or `K+1` ("more than K"), and the program zipper to
its position. A list `L` of abstract states that contains the start, is closed under abstract
steps and contains no halted state proves that the program never halts.

The list is found by an unverified search; only the check `absOK` is trusted, and it is proved
sound below.
-/

namespace C4
open Cmd

structure AConf where
  pos : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  deriving DecidableEq, Repr, Hashable

def cap (K v : Nat) : Nat := min v (K + 1)

def alpha (K : Nat) (c : Config) : AConf :=
  ⟨c.old.length, cap K c.r1, cap K c.r2, cap K c.r3, cap K c.r4⟩

/-- Concrete representatives of an abstract value: itself, or `K+1` and `K+2` for "more". -/
def reps (K a : Nat) : List Nat := if a ≤ K then [a] else [K + 1, K + 2]

def repConfig (p : List Cmd) (s : AConf) (r : Nat) : Config :=
  { r1 := r, r2 := s.a2, r3 := s.a3, r4 := s.a4,
    new := (zipAt p s.pos).1, old := (zipAt p s.pos).2, input := [], output := [] }

/-- Abstract successors: step each representative and abstract the result. -/
def asucc (p : List Cmd) (K : Nat) (s : AConf) : List AConf :=
  (reps K s.a1).map fun r => alpha K (step (repConfig p s r))

/-- The trusted check. Membership goes through a hash set built from `L`. -/
def absOK (p : List Cmd) (K : Nat) (L : List AConf) : Bool :=
  let S : Std.HashSet AConf := Std.HashSet.ofList L
  !(p.contains In) && S.contains (alpha K (init p)) &&
  L.all fun s => !(zipAt p s.pos).1.isEmpty && (asucc p K s).all fun t => S.contains t

/-- Two configurations that agree on everything the abstract step can see. -/
structure Agree (K : Nat) (c c' : Config) : Prop where
  new : c.new = c'.new
  old : c.old = c'.old
  z : c.r1 = 0 ↔ c'.r1 = 0
  r1 : cap K c.r1 = cap K c'.r1
  up : cap K (c.r1 + 1) = cap K (c'.r1 + 1)
  down : cap K (c.r1 - 1) = cap K (c'.r1 - 1)
  r2 : cap K c.r2 = cap K c'.r2
  r3 : cap K c.r3 = cap K c'.r3
  r4 : cap K c.r4 = cap K c'.r4

theorem alpha_step_agree {K : Nat} {c c' : Config} (h : Agree K c c') (hIn : In ∉ c.new) :
    alpha K (step c) = alpha K (step c') := by
  have hn := h.new; have ho := h.old
  unfold step
  rw [← hn, ← ho]
  match hc : c.new with
  | [] => simp [alpha, ho, h.r1, h.r2, h.r3, h.r4]
  | I :: _ => simp [alpha, inc, h.up, h.r2, h.r3, h.r4]
  | D :: _ => simp [alpha, dec, h.down, h.r2, h.r3, h.r4]
  | N :: _ => simp [alpha, h.r1, h.r2, h.r3, h.r4]
  | Out :: _ => simp [alpha, h.r1, h.r2, h.r3, h.r4]
  | In :: _ => simp [hc] at hIn
  | T :: _ =>
    by_cases hz : c.r1 = 0
    · have hz' := h.z.mp hz
      simp [hz, hz', alpha, h.r2, h.r3, h.r4]
    · have hz' : ¬ c'.r1 = 0 := fun e => hz (h.z.mpr e)
      simp [hz, hz', alpha, h.r1, h.r2, h.r3, h.r4]
  | J :: _ =>
    by_cases hz : c.r1 = 0
    · have hz' := h.z.mp hz
      simp [hz, hz', alpha, h.r2, h.r3, h.r4]
    · have hz' : ¬ c'.r1 = 0 := fun e => hz (h.z.mpr e)
      simp [hz, hz', alpha, h.r1, h.r2, h.r3, h.r4]

/-- The representative chosen for a concrete value. -/
def pick (K v : Nat) : Nat := if v ≤ K then v else if v = K + 1 then K + 1 else K + 2

theorem pick_mem (K v : Nat) : pick K v ∈ reps K (cap K v) := by
  unfold pick reps cap
  by_cases h1 : v ≤ K
  · simp [h1, Nat.min_eq_left (Nat.le_succ_of_le h1)]
  · have : min v (K + 1) = K + 1 := by omega
    have hK : ¬ (K + 1 ≤ K) := by omega
    simp [h1, this, hK]
    by_cases h2 : v = K + 1 <;> simp [h2]

theorem cap_cap (K v : Nat) : cap K (cap K v) = cap K v := by unfold cap; omega

/-- Simulation: the abstraction of a concrete step is an abstract successor. -/
theorem alpha_step_mem {p : List Cmd} {K : Nat} {c : Config} (hinv : Inv p c) (hIn : In ∉ c.new) :
    alpha K (step c) ∈ asucc p K (alpha K c) := by
  have hz := zip_of_inv hinv
  unfold asucc
  refine List.mem_map.mpr ⟨pick K c.r1, pick_mem K c.r1, ?_⟩
  symm
  apply alpha_step_agree _ hIn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [repConfig, alpha, hz]
  · simp [repConfig, alpha, hz]
  · simp only [repConfig]; unfold pick; split <;> (try split) <;> omega
  · simp only [repConfig]; unfold pick cap; split <;> (try split) <;> omega
  · simp only [repConfig]; unfold pick cap; split <;> (try split) <;> omega
  · simp only [repConfig]; unfold pick cap; split <;> (try split) <;> omega
  · simp [repConfig, alpha, cap_cap]
  · simp [repConfig, alpha, cap_cap]
  · simp [repConfig, alpha, cap_cap]

theorem not_mem_new {p : List Cmd} {c : Config} (hinv : Inv p c) {x : Cmd} (hx : x ∉ p) :
    x ∉ c.new := by
  intro h; apply hx; unfold Inv at hinv; rw [← hinv]; exact List.mem_append_right _ h

/-- Soundness of the checker. -/
theorem absOK_sound {p : List Cmd} {K : Nat} {L : List AConf} (h : absOK p K L = true) :
    ∀ k, ¬ halted (iter k (init p)) := by
  simp only [absOK, Std.HashSet.contains_ofList, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hIn, h0⟩, hall⟩ := h
  have hInp : In ∉ p := by simpa using hIn
  have key : ∀ k, alpha K (iter k (init p)) ∈ L := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [iter_succ']
      have hinv := inv_iter (inv_init p []) k
      have := alpha_step_mem (K := K) hinv (not_mem_new hinv hInp)
      exact ((hall _ ih).2 _ this)
  intro k hk
  have hinv := inv_iter (inv_init p []) k
  have hne := (hall _ (key k)).1
  have hz := zip_of_inv hinv
  simp only [alpha] at hne
  rw [hz] at hne
  simp at hne
  exact hne hk

/-- Unverified search for a closed list (depth-first, bounded by `fuel`). -/
def explore (p : List Cmd) (K : Nat) (fuel : Nat) : List AConf :=
  let s0 := alpha K (init p)
  go fuel [s0] (Std.HashSet.emptyWithCapacity.insert s0) [s0]
where
  go : Nat → List AConf → Std.HashSet AConf → List AConf → List AConf
    | 0, _, _, acc => acc
    | _, [], _, acc => acc
    | f + 1, s :: todo, seen, acc =>
      let (todo, seen, acc) := (asucc p K s).foldl (fun (td, sn, ac) t =>
        if sn.contains t then (td, sn, ac) else (t :: td, sn.insert t, t :: ac)) (todo, seen, acc)
      go f todo seen acc

/-- Try abstraction levels `K = 1, …, Kmax`. -/
def neverHalts (p : List Cmd) (Kmax fuel : Nat) : Bool :=
  (List.range Kmax).any fun k => absOK p (k + 1) (explore p (k + 1) fuel)

theorem neverHalts_sound {p : List Cmd} {Kmax fuel : Nat} (h : neverHalts p Kmax fuel = true) :
    ∀ k, ¬ halted (iter k (init p)) := by
  simp only [neverHalts, List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  exact absOK_sound hk

end C4
