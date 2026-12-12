import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_DTNT : allProgs (checkProg2 1633 8 100000) 12 2 [D, T, N, T] = true := by native_decide
end C4.BB16
