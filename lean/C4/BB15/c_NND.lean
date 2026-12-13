import C4.Check
set_option maxHeartbeats 0
namespace C4.BB15
open Cmd
theorem c_NND : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [N, N, D] = true := by native_decide
end C4.BB15
