import C4.Check
set_option maxHeartbeats 0
namespace C4.BB17
open Cmd
theorem c_IIDN : allProgs (checkProg2 18796 8 100000) 13 0 [I, I, D, N] = true := by native_decide
end C4.BB17
