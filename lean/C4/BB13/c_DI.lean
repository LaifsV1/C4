import C4.BusyBeaver
namespace C4.BB13
open Cmd
theorem c_DI : allProgs (checkProg 101 8 100000) 11 0 [D, I] = true := by native_decide
end C4.BB13
