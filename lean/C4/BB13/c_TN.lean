import C4.BusyBeaver
namespace C4.BB13
open Cmd
theorem c_TN : allProgs (checkProg 101 8 100000) 11 1 [T, N] = true := by native_decide
end C4.BB13
