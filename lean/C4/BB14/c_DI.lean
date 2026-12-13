import C4.Check
set_option maxHeartbeats 0
namespace C4.BB14
open Cmd
theorem c_DI : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 12 0 [D, I] = true := by native_decide
end C4.BB14
