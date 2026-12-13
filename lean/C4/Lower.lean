import C4.BusyBeaver

/-!
# A lower bound for BB(18): the champion halts after 433,988,378,195,796 steps

`++[>++[->+++>-]>>]` runs far too long to check step by step. Instead:

- Short runs between three points of the program are proved with the counters as variables:
  the outer `[` (position 2), the start of the inner loop body (position 7) and the outer `]`
  (position 17).
- Two passes of the inner loop `[->+++>-]` move the counters by a fixed amount, so `m` double
  passes are one jump of `18 m` steps (`body_jump`, by induction on `m`).
- `sim` strings these moves together. Each move is proved to agree with the real machine, and
  running `sim` (about 150 moves) gives the step count.
-/

namespace C4
namespace Champion18
open Cmd

def P : List Cmd := [I, I, T, N, I, I, T, D, N, I, I, I, N, D, J, N, N, J]

theorem parse_eq : parse "++[>++[->+++>-]>>]" = P := by decide

/-- The machine at position `pos` with counters `c1 … c4`, no input and no output. -/
def cfg (pos c1 c2 c3 c4 : Nat) : Config :=
  { r1 := c1, r2 := c2, r3 := c3, r4 := c4, new := P.drop pos, old := (P.take pos).reverse,
    input := [], output := [] }

theorem start : iter 2 (init P) = cfg 2 2 0 0 0 := by
  simp [iter, step, init, cfg, P, inc]

/-- Outer `[` on a nonzero counter, `>++`, then the inner `[` on `x + 2`. -/
theorem head {a x z y : Nat} (ha : a ≠ 0) : iter 5 (cfg 2 a x z y) = cfg 7 (x + 2) z y a := by
  simp [iter, step, cfg, P, inc, ha]

/-- One pass of `->+++>-` that ends at `]` on a nonzero counter and jumps back in. -/
theorem pass {c1 c2 c3 c4 : Nat} (h : c3 - 1 ≠ 0) :
    iter 9 (cfg 7 c1 c2 c3 c4) = cfg 7 (c3 - 1) c4 (c1 - 1) (c2 + 3) := by
  simp [iter, step, cfg, P, inc, dec, seek, nesting, h]

/-- The last pass: `]` sees 0, then `>>` reaches the outer `]`. -/
theorem pass_exit {c1 c2 c3 c4 : Nat} (h : c3 - 1 = 0) :
    iter 10 (cfg 7 c1 c2 c3 c4) = cfg 17 (c1 - 1) (c2 + 3) 0 c4 := by
  simp [iter, step, cfg, P, inc, dec, h]

/-- The outer `]` on a nonzero counter jumps back to the outer `[`. -/
theorem tail {a b c d : Nat} (ha : a ≠ 0) : iter 1 (cfg 17 a b c d) = cfg 2 a b c d := by
  simp [iter, step, cfg, P, seek, nesting, ha]

theorem tail_halt (b c d : Nat) : halted (step (cfg 17 0 b c d)) := by
  simp [halted, step, cfg, P]

theorem not_halted_17 (a b c d : Nat) : ¬ halted (cfg 17 a b c d) := by
  simp [halted, cfg, P]

theorem body_two {c1 c2 c3 c4 : Nat} (h1 : 3 ≤ c1) (h3 : 2 ≤ c3) :
    iter 18 (cfg 7 c1 c2 c3 c4) = cfg 7 (c1 - 2) (c2 + 3) (c3 - 2) (c4 + 3) := by
  rw [show 18 = 9 + 9 from rfl, iter_add, pass (by omega), pass (by omega)]
  congr 1 <;> omega

/-- `m` double passes of the inner loop in one jump. -/
theorem body_jump : ∀ (m : Nat) {c1 c2 c3 c4 : Nat}, 2 * m + 1 ≤ c1 → 2 * m ≤ c3 →
    iter (18 * m) (cfg 7 c1 c2 c3 c4) = cfg 7 (c1 - 2 * m) (c2 + 3 * m) (c3 - 2 * m) (c4 + 3 * m)
  | 0, _, _, _, _, _, _ => by simp [iter]
  | m + 1, c1, c2, c3, c4, h1, h3 => by
    rw [show 18 * (m + 1) = 18 * m + 18 by omega, iter_add, body_jump m (by omega) (by omega),
      body_two (by omega) (by omega)]
    congr 1 <;> omega

inductive Ph | H | B | E
  deriving DecidableEq

structure St where
  ph : Ph
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  deriving DecidableEq

def pos : Ph → Nat
  | .H => 2
  | .B => 7
  | .E => 17

def conf (s : St) : Config := cfg (pos s.ph) s.c1 s.c2 s.c3 s.c4

/-- One move: a run between two of the three points, or a jump of `m` double passes. -/
def move (s : St) : Option (Nat × St) :=
  match s.ph with
  | .H => if s.c1 = 0 then none else some (5, ⟨.B, s.c2 + 2, s.c3, s.c4, s.c1⟩)
  | .B =>
    let m := min ((s.c1 - 1) / 2) (s.c3 / 2)
    if 0 < m then
      some (18 * m, ⟨.B, s.c1 - 2 * m, s.c2 + 3 * m, s.c3 - 2 * m, s.c4 + 3 * m⟩)
    else if s.c3 - 1 ≠ 0 then some (9, ⟨.B, s.c3 - 1, s.c4, s.c1 - 1, s.c2 + 3⟩)
    else some (10, ⟨.E, s.c1 - 1, s.c2 + 3, 0, s.c4⟩)
  | .E => if s.c1 = 0 then none else some (1, ⟨.H, s.c1, s.c2, s.c3, s.c4⟩)

theorem move_sound {s s' : St} {k : Nat} (h : move s = some (k, s')) : iter k (conf s) = conf s' := by
  obtain ⟨ph, c1, c2, c3, c4⟩ := s
  cases ph with
  | H =>
    simp only [move] at h
    split at h
    · simp at h
    · rename_i ha; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact head ha
  | B =>
    simp only [move] at h
    split at h
    next hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact body_jump _ (by dsimp only at hm ⊢; omega) (by dsimp only at hm ⊢; omega)
    next =>
      split at h
      next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact pass hc
      next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact pass_exit (by dsimp only at hc ⊢; omega)
  | E =>
    simp only [move] at h
    split at h
    · simp at h
    · rename_i ha; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact tail ha

/-- Run moves until the outer `]` sees 0. Returns the steps taken and the final state. -/
def sim : Nat → St → Option (Nat × St)
  | 0, _ => none
  | f + 1, s =>
    if s.ph = .E ∧ s.c1 = 0 then some (0, s)
    else match move s with
      | none => none
      | some (k, s') => (sim f s').map fun r => (k + r.1, r.2)

theorem sim_sound : ∀ (f : Nat) (s e : St) (k : Nat), sim f s = some (k, e) →
    iter k (conf s) = conf e ∧ e.ph = .E ∧ e.c1 = 0
  | 0, _, _, _, h => by simp [sim] at h
  | f + 1, s, e, k, h => by
    simp only [sim] at h
    split at h
    · rename_i hs; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hs⟩
    · split at h
      · simp at h
      · rename_i k1 s' hm
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨k2, e'⟩, hr, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨h1, h2⟩ := sim_sound f s' e' k2 hr
        refine ⟨?_, h2⟩
        rw [iter_add, move_sound hm, h1]

theorem run : sim 1000 ⟨.H, 2, 0, 0, 0⟩ =
    some (433988378195793, ⟨.E, 0, 24110465455386, 0, 24110465455384⟩) := by native_decide

theorem halts : HaltsAt P 433988378195796 := by
  obtain ⟨hrun, -, -⟩ := sim_sound _ _ _ _ run
  have h2 : iter 433988378195795 (init P) = cfg 17 0 24110465455386 0 24110465455384 := by
    rw [show 433988378195795 = 2 + 433988378195793 from rfl, iter_add, start]
    exact hrun
  refine ⟨?_, fun j hj hh => not_halted_17 0 24110465455386 0 24110465455384 ?_⟩
  · rw [show 433988378195796 = 433988378195795 + 1 from rfl, iter_succ', h2]
    exact tail_halt _ _ _
  · rw [← h2]; exact halted_mono (by omega) hh

end Champion18

/-- BB(18) is at least 433,988,378,195,796. -/
theorem bb18_lower {B : Nat} (h : IsBB 18 B) : 433988378195796 ≤ B := by
  have := h.1 Champion18.P (by decide) (by decide) (by decide) _ Champion18.halts
  exact this

end C4
