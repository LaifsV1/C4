import C4.Check
set_option maxHeartbeats 0
namespace C4.BB16
open Cmd
theorem c_NDII : allProgs (checkProg2 1633 8 100000) 12 0 [N, D, I, I] = true := by native_decide
end C4.BB16
