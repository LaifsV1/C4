import C4.Check
set_option maxHeartbeats 0
namespace C4.BB15
open Cmd
theorem c_DTT : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 2 [D, T, T] = true := by native_decide
end C4.BB15
