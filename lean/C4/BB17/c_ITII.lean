import C4.Check
set_option maxHeartbeats 0
namespace C4.BB17
open Cmd
theorem c_ITII : allProgsS (checkProg3 18796 8 100000) (prefixNH3 8 100000) 13 1 [I, T, I, I] = true := by native_decide
end C4.BB17
