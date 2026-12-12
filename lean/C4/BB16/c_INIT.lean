import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_INIT : allProgs (checkProg2 1633 8 100000) 12 1 [I, N, I, T] = true := by native_decide
end C4.BB16
