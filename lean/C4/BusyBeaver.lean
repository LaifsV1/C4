import C4.Abstract

/-!
# Busy beaver values

`IsBB n B`: among programs of `n` commands from `+ - > [ ]` with matched brackets, started on
zero counters with no input, the longest-running halting program takes exactly `B` steps.
-/

namespace C4
open Cmd

def Cmd5 : List Cmd := [I, D, N, T, J]

/-- Brackets match, given `d` currently open. -/
def balB : Nat → List Cmd → Bool
  | d, [] => d == 0
  | d, T :: p => balB (d + 1) p
  | d, J :: p => d != 0 && balB (d - 1) p
  | d, _ :: p => balB d p

def Balanced (p : List Cmd) : Prop := balB 0 p = true
instance (p : List Cmd) : Decidable (Balanced p) := inferInstanceAs (Decidable (balB 0 p = true))

def BBUpper (n B : Nat) : Prop :=
  ∀ p : List Cmd, p.length = n → (∀ x ∈ p, x ∈ Cmd5) → Balanced p → ∀ k, HaltsAt p k → k ≤ B

def IsBB (n B : Nat) : Prop :=
  BBUpper n B ∧ ∃ p : List Cmd, p.length = n ∧ (∀ x ∈ p, x ∈ Cmd5) ∧ Balanced p ∧ HaltsAt p B

theorem balB_le : ∀ (d : Nat) (p : List Cmd), balB d p = true → d ≤ p.length
  | d, [], h => by simp [balB] at h; simp [h]
  | d, x :: p, h => by
    cases x with
    | T => have := balB_le _ p h; simp; omega
    | J =>
      simp only [balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have := balB_le _ p h.2; simp; omega
    | I | D | N | Out | In => have := balB_le d p h; simp; omega

/-- Check `f` on every program `acc.reverse ++ p` with `p` from `Cmd5`, `|p| = n`, `balB d p`. -/
def allProgs (f : List Cmd → Bool) : Nat → Nat → List Cmd → Bool
  | 0, d, acc => if d = 0 then f acc.reverse else true
  | n + 1, d, acc =>
    if n + 1 < d then true
    else allProgs f n d (I :: acc) && allProgs f n d (D :: acc) && allProgs f n d (N :: acc) &&
      allProgs f n (d + 1) (T :: acc) && (if d = 0 then true else allProgs f n (d - 1) (J :: acc))

theorem allProgs_sound (f : List Cmd → Bool) : ∀ (n d : Nat) (acc : List Cmd),
    allProgs f n d acc = true → ∀ p : List Cmd, p.length = n → (∀ x ∈ p, x ∈ Cmd5) →
      balB d p = true → f (acc.reverse ++ p) = true
  | 0, d, acc, h, p, hl, _, hb => by
    match p, hl with
    | [], _ =>
      simp [balB] at hb; subst hb
      simp [allProgs] at h; simpa using h
  | n + 1, d, acc, h, p, hl, hc, hb => by
    match p, hl with
    | x :: p, hl =>
      have hl' : p.length = n := by simpa using hl
      have hc' : ∀ y ∈ p, y ∈ Cmd5 := fun y hy => hc y (List.mem_cons_of_mem _ hy)
      have hle := balB_le d (x :: p) hb
      have hnd : ¬ (n + 1 < d) := by simp at hle; omega
      simp only [allProgs, hnd, ite_false, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hI, hD⟩, hN⟩, hT⟩, hJ⟩ := h
      have hx : x ∈ Cmd5 := hc x (List.mem_cons_self ..)
      have e : ∀ y, (acc.reverse ++ y :: p) = (y :: acc).reverse ++ p := by intro y; simp
      simp only [Cmd5, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [e]; exact allProgs_sound f n d _ hI p hl' hc' hb
      · rw [e]; exact allProgs_sound f n d _ hD p hl' hc' hb
      · rw [e]; exact allProgs_sound f n d _ hN p hl' hc' hb
      · rw [e]; exact allProgs_sound f n (d + 1) _ hT p hl' hc' hb
      · simp only [balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
        simp only [hb.1, ite_false] at hJ
        rw [e]; exact allProgs_sound f n (d - 1) _ hJ p hl' hc' hb.2

/-- Per-program check: halts within `B` steps, or provably never halts. -/
def checkProg (B Kmax fuel : Nat) (p : List Cmd) : Bool :=
  match firstHalt (B + 1) (init p) with
  | some k => decide (k ≤ B)
  | none => neverHalts p Kmax fuel

theorem checkProg_sound {B Kmax fuel : Nat} {p : List Cmd} (h : checkProg B Kmax fuel p = true) :
    ∀ k, HaltsAt p k → k ≤ B := by
  intro k hk
  unfold checkProg at h
  split at h
  · rename_i k0 h0
    have := HaltsAt.unique hk (firstHalt_spec h0)
    simp at h; omega
  · exact absurd hk.1 (neverHalts_sound h k)

theorem bbUpper_of_check {n B Kmax fuel : Nat}
    (h : allProgs (checkProg B Kmax fuel) n 0 [] = true) : BBUpper n B := by
  intro p hl hc hb k hk
  have := allProgs_sound _ n 0 [] h p hl hc hb
  simpa using checkProg_sound this k hk

theorem haltsAt_of_firstHalt {p : List Cmd} {B fuel : Nat} (h : firstHalt fuel (init p) = some B) :
    HaltsAt p B := firstHalt_spec h

end C4
