import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_IDDI : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 12 0 [I, D, D, I] = true := by native_decide
end C4.BB16
