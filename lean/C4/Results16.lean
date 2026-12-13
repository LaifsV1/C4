import C4.Check
import C4.Results15
import C4.BB16.c_III
import C4.BB16.c_DII
import C4.BB16.c_NII
import C4.BB16.c_TII
import C4.BB16.c_IDI
import C4.BB16.c_DDI
import C4.BB16.c_NDI
import C4.BB16.c_TDI
import C4.BB16.c_INI
import C4.BB16.c_DNI
import C4.BB16.c_NNI
import C4.BB16.c_TNI
import C4.BB16.c_ITI
import C4.BB16.c_DTI
import C4.BB16.c_NTI
import C4.BB16.c_TTI
import C4.BB16.c_JTI
import C4.BB16.c_IID
import C4.BB16.c_DID
import C4.BB16.c_NID
import C4.BB16.c_TID
import C4.BB16.c_IDD
import C4.BB16.c_DDD
import C4.BB16.c_NDD
import C4.BB16.c_TDD
import C4.BB16.c_IND
import C4.BB16.c_DND
import C4.BB16.c_NND
import C4.BB16.c_TND
import C4.BB16.c_ITD
import C4.BB16.c_DTD
import C4.BB16.c_NTD
import C4.BB16.c_TTD
import C4.BB16.c_JTD
import C4.BB16.c_IIN
import C4.BB16.c_DIN
import C4.BB16.c_NIN
import C4.BB16.c_TIN
import C4.BB16.c_IDN
import C4.BB16.c_DDN
import C4.BB16.c_NDN
import C4.BB16.c_TDN
import C4.BB16.c_INN
import C4.BB16.c_DNN
import C4.BB16.c_NNN
import C4.BB16.c_TNN
import C4.BB16.c_ITN
import C4.BB16.c_DTN
import C4.BB16.c_NTN
import C4.BB16.c_TTN
import C4.BB16.c_JTN
import C4.BB16.c_IIT
import C4.BB16.c_DIT
import C4.BB16.c_NIT
import C4.BB16.c_TIT
import C4.BB16.c_JIT
import C4.BB16.c_IDT
import C4.BB16.c_DDT
import C4.BB16.c_NDT
import C4.BB16.c_TDT
import C4.BB16.c_JDT
import C4.BB16.c_INT
import C4.BB16.c_DNT
import C4.BB16.c_NNT
import C4.BB16.c_TNT
import C4.BB16.c_JNT
import C4.BB16.c_ITT
import C4.BB16.c_DTT
import C4.BB16.c_NTT
import C4.BB16.c_TTT
import C4.BB16.c_JTT
import C4.BB16.c_IJT
import C4.BB16.c_DJT
import C4.BB16.c_NJT
import C4.BB16.c_TJT

set_option maxHeartbeats 0
namespace C4
open Cmd BB16

theorem bb16_c_JT : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [J, T] = true :=
  allProgsS_of_children (by decide) (by simp [c_IJT, c_DJT, c_NJT, c_TJT])
theorem bb16_c_TT : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 2 [T, T] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITT, c_DTT, c_NTT, c_TTT, c_JTT])
theorem bb16_c_NT : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 1 [N, T] = true :=
  allProgsS_of_children (by decide) (by simp [c_INT, c_DNT, c_NNT, c_TNT, c_JNT])
theorem bb16_c_DT : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 1 [D, T] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDT, c_DDT, c_NDT, c_TDT, c_JDT])
theorem bb16_c_IT : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 1 [I, T] = true :=
  allProgsS_of_children (by decide) (by simp [c_IIT, c_DIT, c_NIT, c_TIT, c_JIT])
theorem bb16_c_T : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 15 1 [T] = true :=
  allProgsS_of_children (by decide) (by simp [bb16_c_IT, bb16_c_DT, bb16_c_NT, bb16_c_TT, bb16_c_JT])
theorem bb16_c_TN : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 1 [T, N] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITN, c_DTN, c_NTN, c_TTN, c_JTN])
theorem bb16_c_NN : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [N, N] = true :=
  allProgsS_of_children (by decide) (by simp [c_INN, c_DNN, c_NNN, c_TNN])
theorem bb16_c_DN : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [D, N] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDN, c_DDN, c_NDN, c_TDN])
theorem bb16_c_IN : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [I, N] = true :=
  allProgsS_of_children (by decide) (by simp [c_IIN, c_DIN, c_NIN, c_TIN])
theorem bb16_c_N : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 15 0 [N] = true :=
  allProgsS_of_children (by decide) (by simp [bb16_c_IN, bb16_c_DN, bb16_c_NN, bb16_c_TN])
theorem bb16_c_TD : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 1 [T, D] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITD, c_DTD, c_NTD, c_TTD, c_JTD])
theorem bb16_c_ND : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [N, D] = true :=
  allProgsS_of_children (by decide) (by simp [c_IND, c_DND, c_NND, c_TND])
theorem bb16_c_DD : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [D, D] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDD, c_DDD, c_NDD, c_TDD])
theorem bb16_c_ID : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [I, D] = true :=
  allProgsS_of_children (by decide) (by simp [c_IID, c_DID, c_NID, c_TID])
theorem bb16_c_D : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 15 0 [D] = true :=
  allProgsS_of_children (by decide) (by simp [bb16_c_ID, bb16_c_DD, bb16_c_ND, bb16_c_TD])
theorem bb16_c_TI : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 1 [T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITI, c_DTI, c_NTI, c_TTI, c_JTI])
theorem bb16_c_NI : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [N, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_INI, c_DNI, c_NNI, c_TNI])
theorem bb16_c_DI : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [D, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDI, c_DDI, c_NDI, c_TDI])
theorem bb16_c_II : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 14 0 [I, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_III, c_DII, c_NII, c_TII])
theorem bb16_c_I : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 15 0 [I] = true :=
  allProgsS_of_children (by decide) (by simp [bb16_c_II, bb16_c_DI, bb16_c_NI, bb16_c_TI])
theorem bb16_root : allProgsS (checkProg3 1633 8 100000) (prefixNH3 8 100000) 16 0 [] = true :=
  allProgsS_of_children (by decide) (by simp [bb16_c_I, bb16_c_D, bb16_c_N, bb16_c_T])

theorem bb16 : IsBB 16 1633 :=
  ⟨bbUpper_of_checkS (n := 15) bb15.1 (by decide) bb16_root,
   parse "+[>++++>+[->]>>]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100000) (by native_decide)⟩

end C4
