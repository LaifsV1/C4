import C4.Check
set_option maxHeartbeats 0
namespace C4.BB15
open Cmd
theorem c_NTII : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 11 1 [N, T, I, I] = true := by native_decide
end C4.BB15
