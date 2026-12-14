import Counters.Main
import Counters.Ring

/-!
# The ring of two counters is the machine of `Spec.lean`

On a list of two counters `>` (`rot1`) is a swap, so `rstep` and `step` agree, and
`decide2` decides halting of `RHalts 2` too.
-/

namespace Counters
open Cmd

def toR (c : Config) : RConfig := ⟨[c.r1, c.r2], c.new, c.old⟩

theorem rstep_toR (c : Config) : rstep (toR c) = toR (step c) := by
  rcases c with ⟨a, b, _ | ⟨x, new⟩, old⟩
  · rfl
  · cases x <;> simp [rstep, step, toR, rot1] <;> split <;> rfl

theorem riter_toR (n : Nat) (c : Config) : riter n (toR c) = toR (iter n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [riter, iter, rstep_toR, ih]

theorem rhalts_two (p : List Cmd) : RHalts 2 p ↔ Halts p 0 0 := by
  refine exists_congr fun n => ?_
  have := riter_toR n ⟨0, 0, p, []⟩
  simp only [toR] at this
  simp only [List.replicate, this, halted]

theorem decide2_ring (p : List Cmd) (hp : Balanced p) :
    decide2 p 0 0 = true ↔ RHalts 2 p := by
  rw [rhalts_two]; exact decide2_spec p hp 0 0

end Counters
