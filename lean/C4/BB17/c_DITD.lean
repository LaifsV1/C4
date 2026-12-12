import C4.Check
set_option maxHeartbeats 0
namespace C4.BB17
open Cmd
theorem c_DITD : allProgs (checkProg2 18796 8 100000) 13 1 [D, I, T, D] = true := by native_decide
end C4.BB17
