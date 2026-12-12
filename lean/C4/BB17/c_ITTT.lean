import C4.Check
set_option maxHeartbeats 0
namespace C4.BB17
open Cmd
theorem c_ITTT : allProgs (checkProg2 18796 8 100000) 13 3 [I, T, T, T] = true := by native_decide
end C4.BB17
