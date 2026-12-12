import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_TDTD : allProgs (checkProg2 1633 8 100000) 12 2 [T, D, T, D] = true := by native_decide
end C4.BB16
