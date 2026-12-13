import C4.Check
import C4.Results13
import C4.BB14.c_III
import C4.BB14.c_DII
import C4.BB14.c_NII
import C4.BB14.c_TII
import C4.BB14.c_IDI
import C4.BB14.c_DDI
import C4.BB14.c_NDI
import C4.BB14.c_TDI
import C4.BB14.c_INI
import C4.BB14.c_DNI
import C4.BB14.c_NNI
import C4.BB14.c_TNI
import C4.BB14.c_ITI
import C4.BB14.c_DTI
import C4.BB14.c_NTI
import C4.BB14.c_TTI
import C4.BB14.c_JTI

set_option maxHeartbeats 0
namespace C4
open Cmd BB14

theorem bb14_c_TI : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 12 1 [T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITI, c_DTI, c_NTI, c_TTI, c_JTI])
theorem bb14_c_NI : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 12 0 [N, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_INI, c_DNI, c_NNI, c_TNI])
theorem bb14_c_DI : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 12 0 [D, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDI, c_DDI, c_NDI, c_TDI])
theorem bb14_c_II : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 12 0 [I, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_III, c_DII, c_NII, c_TII])
theorem bb14_c_I : allProgsS (checkProg3 266 8 100000) (prefixNH3 8 100000) 13 0 [I] = true :=
  allProgsS_of_children (by decide) (by simp [bb14_c_II, bb14_c_DI, bb14_c_NI, bb14_c_TI])

theorem bb14 : IsBB 14 266 :=
  ⟨bbUpper_of_checkNF (n := 13) bb13.1 (by decide) bb14_c_I,
   parse "+[>++>+[->]>>]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100000) (by native_decide)⟩

end C4
