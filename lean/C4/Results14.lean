import C4.Check
import C4.Results13
import C4.BB14.c_II
import C4.BB14.c_DI
import C4.BB14.c_NI
import C4.BB14.c_TI
import C4.BB14.c_ID
import C4.BB14.c_DD
import C4.BB14.c_ND
import C4.BB14.c_TD
import C4.BB14.c_IN
import C4.BB14.c_DN
import C4.BB14.c_NN
import C4.BB14.c_TN
import C4.BB14.c_IT
import C4.BB14.c_DT
import C4.BB14.c_NT
import C4.BB14.c_TT
import C4.BB14.c_JT

set_option maxHeartbeats 0
namespace C4
open Cmd BB14

theorem bb14_c_T : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 13 1 [T] = true :=
  allProgsS_of_children (by decide) (by simp [c_IT, c_DT, c_NT, c_TT, c_JT])
theorem bb14_c_N : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 13 0 [N] = true :=
  allProgsS_of_children (by decide) (by simp [c_IN, c_DN, c_NN, c_TN])
theorem bb14_c_D : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 13 0 [D] = true :=
  allProgsS_of_children (by decide) (by simp [c_ID, c_DD, c_ND, c_TD])
theorem bb14_c_I : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 13 0 [I] = true :=
  allProgsS_of_children (by decide) (by simp [c_II, c_DI, c_NI, c_TI])
theorem bb14_root : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 14 0 [] = true :=
  allProgsS_of_children (by decide) (by simp [bb14_c_I, bb14_c_D, bb14_c_N, bb14_c_T])

theorem bb14 : IsBB 14 266 :=
  ⟨bbUpper_of_checkS (n := 13) bb13.1 (by decide) bb14_root,
   parse "+[>++>+[->]>>]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100000) (by native_decide)⟩

end C4
