import C4.Check
set_option maxHeartbeats 0
namespace C4.BB14
open Cmd
theorem c_TNN : allProgs (checkProg2 266 8 100000) 11 1 [T, N, N] = true := by native_decide
end C4.BB14
