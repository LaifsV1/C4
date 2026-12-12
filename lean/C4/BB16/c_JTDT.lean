import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_JTDT : allProgs (checkProg2 1633 8 100000) 12 1 [J, T, D, T] = true := by native_decide
end C4.BB16
