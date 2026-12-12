import C4.BusyBeaver
import C4.Finder

/-! The per-program check with all three methods: run to halt, abstract interpretation, bouncers. -/

namespace C4

def checkProg2 (B Kmax fuel : Nat) (p : List Cmd) : Bool :=
  match firstHalt (B + 1) (init p) with
  | some k => decide (k ≤ B)
  | none => neverHalts p Kmax fuel || bouncer p

theorem checkProg2_sound {B Kmax fuel : Nat} {p : List Cmd} (h : checkProg2 B Kmax fuel p = true) :
    ∀ k, HaltsAt p k → k ≤ B := by
  intro k hk
  unfold checkProg2 at h
  split at h
  · rename_i k0 h0
    have := HaltsAt.unique hk (firstHalt_spec h0)
    simp at h; omega
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd hk.1 (neverHalts_sound h k)
    · exact absurd hk.1 (bouncer_sound h k)

theorem bbUpper_of_check2 {n B Kmax fuel : Nat}
    (h : allProgs (checkProg2 B Kmax fuel) n 0 [] = true) : BBUpper n B := by
  intro p hl hc hb k hk
  have := allProgs_sound _ n 0 [] h p hl hc hb
  simpa using checkProg2_sound this k hk

end C4
