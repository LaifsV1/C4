import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_DIN : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 13 0 [D, I, N] = true := by native_decide
end C4.BB16
