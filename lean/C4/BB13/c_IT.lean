import C4.BusyBeaver
namespace C4.BB13
open Cmd
theorem c_IT : allProgs (checkProg 101 8 100000) 11 1 [I, T] = true := by native_decide
end C4.BB13
