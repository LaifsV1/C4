import C4.Check
set_option maxHeartbeats 0
namespace C4.BB15
open Cmd
theorem c_NNDI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 11 0 [N, N, D, I] = true := by native_decide
end C4.BB15
