import C4.Check
set_option maxHeartbeats 0
namespace C4.BB17
open Cmd
theorem c_DIDI : allProgs (checkProg2 18796 8 100000) 13 0 [D, I, D, I] = true := by native_decide
end C4.BB17
