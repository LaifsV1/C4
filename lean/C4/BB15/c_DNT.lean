import C4.Check
set_option maxHeartbeats 0
namespace C4.BB15
open Cmd
theorem c_DNT : allProgs (checkProg2 279 8 100000) 12 1 [D, N, T] = true := by native_decide
end C4.BB15
