import C4.Check
import C4.Results14
import C4.BB15.c_IIII
import C4.BB15.c_DIII
import C4.BB15.c_NIII
import C4.BB15.c_TIII
import C4.BB15.c_IDII
import C4.BB15.c_DDII
import C4.BB15.c_NDII
import C4.BB15.c_TDII
import C4.BB15.c_INII
import C4.BB15.c_DNII
import C4.BB15.c_NNII
import C4.BB15.c_TNII
import C4.BB15.c_ITII
import C4.BB15.c_DTII
import C4.BB15.c_NTII
import C4.BB15.c_TTII
import C4.BB15.c_JTII
import C4.BB15.c_IIDI
import C4.BB15.c_DIDI
import C4.BB15.c_NIDI
import C4.BB15.c_TIDI
import C4.BB15.c_IDDI
import C4.BB15.c_DDDI
import C4.BB15.c_NDDI
import C4.BB15.c_TDDI
import C4.BB15.c_INDI
import C4.BB15.c_DNDI
import C4.BB15.c_NNDI
import C4.BB15.c_TNDI
import C4.BB15.c_ITDI
import C4.BB15.c_DTDI
import C4.BB15.c_NTDI
import C4.BB15.c_TTDI
import C4.BB15.c_JTDI
import C4.BB15.c_IINI
import C4.BB15.c_DINI
import C4.BB15.c_NINI
import C4.BB15.c_TINI
import C4.BB15.c_IDNI
import C4.BB15.c_DDNI
import C4.BB15.c_NDNI
import C4.BB15.c_TDNI
import C4.BB15.c_INNI
import C4.BB15.c_DNNI
import C4.BB15.c_NNNI
import C4.BB15.c_TNNI
import C4.BB15.c_ITNI
import C4.BB15.c_DTNI
import C4.BB15.c_NTNI
import C4.BB15.c_TTNI
import C4.BB15.c_JTNI
import C4.BB15.c_IITI
import C4.BB15.c_DITI
import C4.BB15.c_NITI
import C4.BB15.c_TITI
import C4.BB15.c_JITI
import C4.BB15.c_IDTI
import C4.BB15.c_DDTI
import C4.BB15.c_NDTI
import C4.BB15.c_TDTI
import C4.BB15.c_JDTI
import C4.BB15.c_INTI
import C4.BB15.c_DNTI
import C4.BB15.c_NNTI
import C4.BB15.c_TNTI
import C4.BB15.c_JNTI
import C4.BB15.c_ITTI
import C4.BB15.c_DTTI
import C4.BB15.c_NTTI
import C4.BB15.c_TTTI
import C4.BB15.c_JTTI
import C4.BB15.c_IJTI
import C4.BB15.c_DJTI
import C4.BB15.c_NJTI
import C4.BB15.c_TJTI

set_option maxHeartbeats 0
namespace C4
open Cmd BB15

theorem bb15_c_JTI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [J, T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IJTI, c_DJTI, c_NJTI, c_TJTI])
theorem bb15_c_TTI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 2 [T, T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITTI, c_DTTI, c_NTTI, c_TTTI, c_JTTI])
theorem bb15_c_NTI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 1 [N, T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_INTI, c_DNTI, c_NNTI, c_TNTI, c_JNTI])
theorem bb15_c_DTI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 1 [D, T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDTI, c_DDTI, c_NDTI, c_TDTI, c_JDTI])
theorem bb15_c_ITI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 1 [I, T, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IITI, c_DITI, c_NITI, c_TITI, c_JITI])
theorem bb15_c_TI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 13 1 [T, I] = true :=
  allProgsS_of_children (by decide) (by simp [bb15_c_ITI, bb15_c_DTI, bb15_c_NTI, bb15_c_TTI, bb15_c_JTI])
theorem bb15_c_TNI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 1 [T, N, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITNI, c_DTNI, c_NTNI, c_TTNI, c_JTNI])
theorem bb15_c_NNI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [N, N, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_INNI, c_DNNI, c_NNNI, c_TNNI])
theorem bb15_c_DNI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [D, N, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDNI, c_DDNI, c_NDNI, c_TDNI])
theorem bb15_c_INI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [I, N, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IINI, c_DINI, c_NINI, c_TINI])
theorem bb15_c_NI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 13 0 [N, I] = true :=
  allProgsS_of_children (by decide) (by simp [bb15_c_INI, bb15_c_DNI, bb15_c_NNI, bb15_c_TNI])
theorem bb15_c_TDI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 1 [T, D, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITDI, c_DTDI, c_NTDI, c_TTDI, c_JTDI])
theorem bb15_c_NDI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [N, D, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_INDI, c_DNDI, c_NNDI, c_TNDI])
theorem bb15_c_DDI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [D, D, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDDI, c_DDDI, c_NDDI, c_TDDI])
theorem bb15_c_IDI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [I, D, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IIDI, c_DIDI, c_NIDI, c_TIDI])
theorem bb15_c_DI : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 13 0 [D, I] = true :=
  allProgsS_of_children (by decide) (by simp [bb15_c_IDI, bb15_c_DDI, bb15_c_NDI, bb15_c_TDI])
theorem bb15_c_TII : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 1 [T, I, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_ITII, c_DTII, c_NTII, c_TTII, c_JTII])
theorem bb15_c_NII : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [N, I, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_INII, c_DNII, c_NNII, c_TNII])
theorem bb15_c_DII : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [D, I, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IDII, c_DDII, c_NDII, c_TDII])
theorem bb15_c_III : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 12 0 [I, I, I] = true :=
  allProgsS_of_children (by decide) (by simp [c_IIII, c_DIII, c_NIII, c_TIII])
theorem bb15_c_II : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 13 0 [I, I] = true :=
  allProgsS_of_children (by decide) (by simp [bb15_c_III, bb15_c_DII, bb15_c_NII, bb15_c_TII])
theorem bb15_c_I : allProgsS (checkProg3 279 8 100000) (prefixNH3 8 100000) 14 0 [I] = true :=
  allProgsS_of_children (by decide) (by simp [bb15_c_II, bb15_c_DI, bb15_c_NI, bb15_c_TI])

theorem bb15 : IsBB 15 279 :=
  ⟨bbUpper_of_checkNF (n := 14) bb14.1 (by decide) bb15_c_I,
   parse "+[>++>+[->]->>]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100000) (by native_decide)⟩

end C4
