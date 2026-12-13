import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_TNII : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 12 1 [T, N, I, I] = true := by native_decide
end C4.BB16
