import C4.Check
set_option maxHeartbeats 0
namespace C4.BB14
open Cmd
theorem c_TN : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 12 1 [T, N] = true := by native_decide
end C4.BB14
