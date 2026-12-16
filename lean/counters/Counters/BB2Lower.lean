import Counters.BB2

/-!
# An exponential lower bound for the two-counter busy beaver

The program `+…+ [->++>]> [->++>]> …` doubles the current counter once per block, so
with `k` blocks it halts with at least `2 ^ k` in a counter. Each step adds at most 1 to
the sum of the counters, so it runs for at least `2 ^ k` steps, and `bb2_upper` gives
`2 ^ ((n - 1) / 8) ≤ bb2 n`.
-/

namespace Counters
open Cmd

/-! ## Each step adds at most 1 to the counters -/

theorem step_sum (c : Config) : (step c).r1 + (step c).r2 ≤ c.r1 + c.r2 + 1 := by
  obtain ⟨a, b, new, old⟩ := c
  rcases new with _ | ⟨x, new⟩
  · simp [step]
  · cases x <;> simp only [step] <;> (try split) <;> (try simp) <;> omega

theorem iter_sum : ∀ (j : Nat) (c : Config),
    (iter j c).r1 + (iter j c).r2 ≤ c.r1 + c.r2 + j
  | 0, _ => by simp [iter]
  | j + 1, c => by
    have := iter_sum j (step c); have := step_sum c
    simp only [iter]; omega

/-! ## The doubling chain -/

/-- `[->++>]`, which moves `x` from the current counter to the other as `2x`. -/
def dbl : Prog := .loop (.dec (.swap (.inc (.inc (.swap .nil))))) .nil

theorem dbl_exec : ∀ (x o : Nat), Exec dbl (x, o) (0, o + 2 * x)
  | 0, o => .skip (.nil _)
  | x + 1, o => by
    have h := dbl_exec x (o + 2)
    refine .iter (by omega) (.dec (.swap (.inc (.inc (.swap (.nil _)))))) ?_ (.nil _)
    simpa [dbl, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using h

/-- `k` blocks `[->++>]>`. -/
def chain : Nat → Prog
  | 0 => .nil
  | k + 1 => .loop (.dec (.swap (.inc (.inc (.swap .nil))))) (.swap (chain k))

theorem chain_exec : ∀ (k x : Nat), Exec (chain k) (x, 0) (2 ^ k * x, 0)
  | 0, x => by simpa [chain] using Exec.nil (x, 0)
  | k + 1, x => by
    have h := chain_exec k (2 * x)
    rw [show 2 ^ (k + 1) * x = 2 ^ k * (2 * x) by rw [Nat.pow_succ]; ring]
    exact Exec.loop_split.2 ⟨_, by simpa [dbl] using dbl_exec x 0, .swap h⟩

/-- `r` increments in front of `t`. -/
def pad : Nat → Prog → Prog
  | 0, t => t
  | r + 1, t => .inc (pad r t)

theorem pad_exec {t s} : ∀ (r c : Nat), Exec t (c + r, 0) s → Exec (pad r t) (c, 0) s
  | 0, _, h => h
  | r + 1, c, h => .inc (pad_exec r (c + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using h))

theorem pad_len (t : Prog) : ∀ r, (pad r t).flat.length = r + t.flat.length
  | 0 => by simp [pad]
  | r + 1 => by simp [pad, Prog.flat, pad_len t r]; omega

theorem chain_len : ∀ k, (chain k).flat.length = 8 * k
  | 0 => rfl
  | k + 1 => by simp [chain, Prog.flat, chain_len k]; omega

/-! ## The bound -/

/-- A program that halts from `start p` with sum `v` in its counters ran at least `v`
steps, so `bb2` is at least `v`. -/
theorem bb2_ge_exec {t : Prog} {n : Nat} {a b : Nat} (hn : t.flat.length = n)
    (h : Exec t (0, 0) (a, b)) : a + b ≤ bb2 n := by
  obtain ⟨k, hk, -⟩ := forward h [] []
  simp only [List.append_nil] at hk
  have hk' : iter k (start t.flat) = ⟨a, b, [], t.flat.reverse⟩ := hk
  have hhalt : halted (iter k (start t.flat)) := by rw [hk']; rfl
  have hj := bb2_upper ⟨t, rfl⟩ hn ⟨k, hhalt⟩
  -- both are halted, so they are the same configuration
  have e : iter (bb2 n) (start t.flat) = iter k (start t.flat) := by
    have h1 := iter_add (bb2 n) k (start t.flat)
    have h2 := iter_add k (bb2 n) (start t.flat)
    rw [iter_halted hj, Nat.add_comm] at h1
    rw [iter_halted hhalt] at h2
    rw [← h1, h2]
  have := iter_sum (bb2 n) (start t.flat)
  rw [e, hk'] at this
  simpa [start] using this

/-- The two-counter busy beaver grows at least exponentially. -/
theorem bb2_lower {n : Nat} (hn : 0 < n) : 2 ^ ((n - 1) / 8) ≤ bb2 n := by
  set k := (n - 1) / 8
  set r := n - 8 * k
  have hlen : (pad r (chain k)).flat.length = n := by
    rw [pad_len, chain_len]; omega
  have hex : Exec (pad r (chain k)) (0, 0) (2 ^ k * r, 0) :=
    pad_exec r 0 (by simpa using chain_exec k r)
  have := bb2_ge_exec hlen hex
  have hr : 1 ≤ r := by omega
  calc 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ hr
    _ ≤ bb2 n := by simpa using this

end Counters
