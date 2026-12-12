import C4.Check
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
import C4.BB14.c_IID
import C4.BB14.c_DID
import C4.BB14.c_NID
import C4.BB14.c_TID
import C4.BB14.c_IDD
import C4.BB14.c_DDD
import C4.BB14.c_NDD
import C4.BB14.c_TDD
import C4.BB14.c_IND
import C4.BB14.c_DND
import C4.BB14.c_NND
import C4.BB14.c_TND
import C4.BB14.c_ITD
import C4.BB14.c_DTD
import C4.BB14.c_NTD
import C4.BB14.c_TTD
import C4.BB14.c_JTD
import C4.BB14.c_IIN
import C4.BB14.c_DIN
import C4.BB14.c_NIN
import C4.BB14.c_TIN
import C4.BB14.c_IDN
import C4.BB14.c_DDN
import C4.BB14.c_NDN
import C4.BB14.c_TDN
import C4.BB14.c_INN
import C4.BB14.c_DNN
import C4.BB14.c_NNN
import C4.BB14.c_TNN
import C4.BB14.c_ITN
import C4.BB14.c_DTN
import C4.BB14.c_NTN
import C4.BB14.c_TTN
import C4.BB14.c_JTN
import C4.BB14.c_IIT
import C4.BB14.c_DIT
import C4.BB14.c_NIT
import C4.BB14.c_TIT
import C4.BB14.c_JIT
import C4.BB14.c_IDT
import C4.BB14.c_DDT
import C4.BB14.c_NDT
import C4.BB14.c_TDT
import C4.BB14.c_JDT
import C4.BB14.c_INT
import C4.BB14.c_DNT
import C4.BB14.c_NNT
import C4.BB14.c_TNT
import C4.BB14.c_JNT
import C4.BB14.c_ITT
import C4.BB14.c_DTT
import C4.BB14.c_NTT
import C4.BB14.c_TTT
import C4.BB14.c_JTT
import C4.BB14.c_IJT
import C4.BB14.c_DJT
import C4.BB14.c_NJT
import C4.BB14.c_TJT

set_option maxHeartbeats 0
namespace C4
open Cmd BB14

theorem bb14_c_JT : allProgs (checkProg2 266 8 100000) 12 0 [J, T] = true := by
  rw [allProgs]; simp [c_IJT, c_DJT, c_NJT, c_TJT]
theorem bb14_c_TT : allProgs (checkProg2 266 8 100000) 12 2 [T, T] = true := by
  rw [allProgs]; simp [c_ITT, c_DTT, c_NTT, c_TTT, c_JTT]
theorem bb14_c_NT : allProgs (checkProg2 266 8 100000) 12 1 [N, T] = true := by
  rw [allProgs]; simp [c_INT, c_DNT, c_NNT, c_TNT, c_JNT]
theorem bb14_c_DT : allProgs (checkProg2 266 8 100000) 12 1 [D, T] = true := by
  rw [allProgs]; simp [c_IDT, c_DDT, c_NDT, c_TDT, c_JDT]
theorem bb14_c_IT : allProgs (checkProg2 266 8 100000) 12 1 [I, T] = true := by
  rw [allProgs]; simp [c_IIT, c_DIT, c_NIT, c_TIT, c_JIT]
theorem bb14_c_T : allProgs (checkProg2 266 8 100000) 13 1 [T] = true := by
  rw [allProgs]; simp [bb14_c_IT, bb14_c_DT, bb14_c_NT, bb14_c_TT, bb14_c_JT]
theorem bb14_c_TN : allProgs (checkProg2 266 8 100000) 12 1 [T, N] = true := by
  rw [allProgs]; simp [c_ITN, c_DTN, c_NTN, c_TTN, c_JTN]
theorem bb14_c_NN : allProgs (checkProg2 266 8 100000) 12 0 [N, N] = true := by
  rw [allProgs]; simp [c_INN, c_DNN, c_NNN, c_TNN]
theorem bb14_c_DN : allProgs (checkProg2 266 8 100000) 12 0 [D, N] = true := by
  rw [allProgs]; simp [c_IDN, c_DDN, c_NDN, c_TDN]
theorem bb14_c_IN : allProgs (checkProg2 266 8 100000) 12 0 [I, N] = true := by
  rw [allProgs]; simp [c_IIN, c_DIN, c_NIN, c_TIN]
theorem bb14_c_N : allProgs (checkProg2 266 8 100000) 13 0 [N] = true := by
  rw [allProgs]; simp [bb14_c_IN, bb14_c_DN, bb14_c_NN, bb14_c_TN]
theorem bb14_c_TD : allProgs (checkProg2 266 8 100000) 12 1 [T, D] = true := by
  rw [allProgs]; simp [c_ITD, c_DTD, c_NTD, c_TTD, c_JTD]
theorem bb14_c_ND : allProgs (checkProg2 266 8 100000) 12 0 [N, D] = true := by
  rw [allProgs]; simp [c_IND, c_DND, c_NND, c_TND]
theorem bb14_c_DD : allProgs (checkProg2 266 8 100000) 12 0 [D, D] = true := by
  rw [allProgs]; simp [c_IDD, c_DDD, c_NDD, c_TDD]
theorem bb14_c_ID : allProgs (checkProg2 266 8 100000) 12 0 [I, D] = true := by
  rw [allProgs]; simp [c_IID, c_DID, c_NID, c_TID]
theorem bb14_c_D : allProgs (checkProg2 266 8 100000) 13 0 [D] = true := by
  rw [allProgs]; simp [bb14_c_ID, bb14_c_DD, bb14_c_ND, bb14_c_TD]
theorem bb14_c_TI : allProgs (checkProg2 266 8 100000) 12 1 [T, I] = true := by
  rw [allProgs]; simp [c_ITI, c_DTI, c_NTI, c_TTI, c_JTI]
theorem bb14_c_NI : allProgs (checkProg2 266 8 100000) 12 0 [N, I] = true := by
  rw [allProgs]; simp [c_INI, c_DNI, c_NNI, c_TNI]
theorem bb14_c_DI : allProgs (checkProg2 266 8 100000) 12 0 [D, I] = true := by
  rw [allProgs]; simp [c_IDI, c_DDI, c_NDI, c_TDI]
theorem bb14_c_II : allProgs (checkProg2 266 8 100000) 12 0 [I, I] = true := by
  rw [allProgs]; simp [c_III, c_DII, c_NII, c_TII]
theorem bb14_c_I : allProgs (checkProg2 266 8 100000) 13 0 [I] = true := by
  rw [allProgs]; simp [bb14_c_II, bb14_c_DI, bb14_c_NI, bb14_c_TI]
theorem bb14_root : allProgs (checkProg2 266 8 100000) 14 0 [] = true := by
  rw [allProgs]; simp [bb14_c_I, bb14_c_D, bb14_c_N, bb14_c_T]

theorem bb14 : IsBB 14 266 :=
  ⟨bbUpper_of_check2 bb14_root,
   parse "+[>++>+[->]>>]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100000) (by native_decide)⟩

end C4
