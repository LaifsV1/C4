import C4.BusyBeaver
import C4.BB13.c_II
import C4.BB13.c_DI
import C4.BB13.c_NI
import C4.BB13.c_TI
import C4.BB13.c_ID
import C4.BB13.c_DD
import C4.BB13.c_ND
import C4.BB13.c_TD
import C4.BB13.c_IN
import C4.BB13.c_DN
import C4.BB13.c_NN
import C4.BB13.c_TN
import C4.BB13.c_IT
import C4.BB13.c_DT
import C4.BB13.c_NT
import C4.BB13.c_TT
import C4.BB13.c_JT

namespace C4
open Cmd BB13

theorem bb13_c_I : allProgs (checkProg 101 8 100000) 12 0 [I] = true := by
  rw [allProgs]; simp [c_II, c_DI, c_NI, c_TI]
theorem bb13_c_D : allProgs (checkProg 101 8 100000) 12 0 [D] = true := by
  rw [allProgs]; simp [c_ID, c_DD, c_ND, c_TD]
theorem bb13_c_N : allProgs (checkProg 101 8 100000) 12 0 [N] = true := by
  rw [allProgs]; simp [c_IN, c_DN, c_NN, c_TN]
theorem bb13_c_T : allProgs (checkProg 101 8 100000) 12 1 [T] = true := by
  rw [allProgs]; simp [c_IT, c_DT, c_NT, c_TT, c_JT]
theorem bb13_all : allProgs (checkProg 101 8 100000) 13 0 [] = true := by
  rw [allProgs]; simp [bb13_c_I, bb13_c_D, bb13_c_N, bb13_c_T]

theorem bb13 : IsBB 13 101 :=
  ⟨bbUpper_of_check bb13_all,
   parse "+[>++[->]+>>]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 1000) (by native_decide)⟩

end C4
