import Counters.Functions
import Counters.Tight
import Counters.Ring2
import Counters.BB2Lower
import Counters.Universal

/-! `lake build` prints these: the axioms behind the main theorem, and a few runs of the decider. -/

namespace Counters

#print axioms decide2_spec
#print axioms decide2_ring
#print axioms bb2_upper
#print axioms bb2_attained
#print axioms bb2_lower
#print axioms Computes.shape
#print axioms Computes.boolean
#print axioms noParity
#print axioms noPrimality
#print axioms noGcd
#print axioms noSquare
#print axioms noExponential
#print axioms noSqrt
#print axioms noLog
#print axioms doubleComputes
#print axioms halfComputes
#print axioms Growth.linearSpace_quadraticTime
#print axioms Growth.tight

private def P (s : String) : List Cmd := s.toList.filterMap fun
  | '+' => some .I | '-' => some .D | '>' => some .N | '[' => some .T | ']' => some .J | _ => none

-- `[[->++>]>-]` maps u ↦ 2u - 1 each pass: it halts only from u = 0 (u = 1 repeats, u ≥ 2 grows).
#eval [0, 1, 2, 3, 7].map fun c => decide2 (P "[[->++>]>-]") c 0   -- [true, false, false, false, false]
-- slope 1: `[[->+>]>+>[->+>]>-]` maps u ↦ u.
#eval [0, 1, 2, 3, 7].map fun c => decide2 (P "[[->+>]>+>[->+>]>-]") c 0   -- [true, false, false, false, false]
#eval decide2 (P "+[]") 0 0   -- false
#eval decide2 (P "[-]") 5 3   -- true

#print axioms universal

/-- Steps until the ring machine halts, if within `fuel`. -/
private def firstStop (fuel : Nat) (c : RConfig) : Option Nat := Id.run do
  let mut c := c
  for i in [0:fuel] do
    if c.new = [] then return some i
    c := rstep c
  return none

-- The Minsky machine "while a > 0, a -= 1", compiled for rings of 3 and 4 counters, a = 0, 1, 2:
#eval [3, 4].map fun k => [0, 1, 2].map fun a =>
  firstStop 100000 ⟨List.replicate k 0, compile k [.dec false 0 1] a 0, []⟩
-- A machine that never halts:
#eval [3, 4].map fun k => firstStop 100000 ⟨List.replicate k 0, compile k [.inc false 0] 1 0, []⟩

end Counters
