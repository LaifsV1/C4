import Counters.Inner

/-!
# Property (ii): `Holds sh fam → Holds (summ p sh) (app p fam)`
-/

namespace Counters

theorem loopS_sound {b : Prog} (ihb : ∀ sh fam, Holds sh fam → Holds (summ b sh) (app b fam)) :
    ∀ sh fam, Holds sh fam → Holds (loopS b (summ b) sh) (app (.loop b .nil) fam)
  | .one T, fam, h => h.one_app _
  | .lin sc γ T K D, fam, h => by
    have h' := h
    obtain ⟨hK, hD, F, hF, hfam⟩ := h
    simp only [loopS]
    split
    · rename_i h0
      obtain ⟨rfl, rfl⟩ := h0
      refine ⟨hK, hD, F, hF, fun u hu x => ?_⟩
      rw [app_at hfam u hu]
      simp only [orient, Bool.false_eq_true, ↓reduceIte]
      exact Exec.loop_zero_iff
    · rename_i h0
      have hent : ∀ u, entryT sc T K ≤ u → (orient sc (F u) γ).1 ≠ 0 := by
        intro u hu
        cases sc
        · simp only [orient, Bool.false_eq_true, ↓reduceIte]; simpa using h0
        · simp only [orient, ↓reduceIte]
          have := hF.ge hD 1 u (by simpa [entryT] using hu); omega
      have h1 : Holds (.lin sc γ (entryT sc T K) K D) fam := h'.lin_mono (le_entryT sc T K)
      have hat := app_at (p := .loop b .nil) hfam
      split
      · rename_i α ht
        split
        · rename_i hα
          have := ihb _ _ h1
          refine this.congr fun u hu x => ?_
          have hu' : entryT sc T K ≤ u := Nat.le_trans (summ_T b (.lin sc γ (entryT sc T K) K D)) hu
          rw [app_at hfam u (Nat.le_trans (le_entryT sc T K) hu'),
            app_at hfam u (Nat.le_trans (le_entryT sc T K) hu')]
          exact (loop_alpha_zero ht hα (hent u hu')).symm
        · rename_i hα
          refine Holds.never fun u hu x hx => ?_
          rw [hat u (Nat.le_trans (le_entryT sc T K) hu)] at hx
          exact loop_alpha_pos ht hα (hent u hu) hx
      · rename_i α ht
        intro u v x y hu hv hx hy
        rw [hat u (Nat.le_trans (le_entryT sc T K) hu)] at hx
        rw [hat v (Nat.le_trans (le_entryT sc T K) hv)] at hy
        rw [loop_forget ht (hent u hu) hx, loop_forget ht (hent v hv) hy]
      · rename_i ht
        refine innerS_sound (fun s => (exec_sl (tailInfo_none ht)).mpr rfl) hK hD
          (hF.mono (le_entryT sc T K)) (fun u hu => hfam u (Nat.le_trans (le_entryT sc T K) hu))
          (fun hsc u hu => ?_) (fun hsc => ?_)
        · subst hsc; exact hF.ge hD 1 u (by simpa [entryT] using hu)
        · subst hsc; simpa using h0

theorem summ_sound : ∀ (p : Prog) (sh : Shape) (fam : Fam), Holds sh fam → Holds (summ p sh) (app p fam)
  | .nil, sh, fam, h => h.congr fun u _ x => ⟨fun hx => ⟨x, hx, .nil _⟩, fun ⟨s, hs, e⟩ => by cases e; exact hs⟩
  | .inc p, sh, fam, h => (summ_sound p _ _ (incS_sound h)).congr fun u _ x => by
      constructor
      · rintro ⟨s, ⟨s0, hs0, rfl⟩, e⟩; exact ⟨s0, hs0, .inc e⟩
      · rintro ⟨⟨c, o⟩, hs, e⟩; cases e; exact ⟨_, ⟨_, hs, rfl⟩, ‹_›⟩
  | .dec p, sh, fam, h => (summ_sound p _ _ (decS_sound h)).congr fun u _ x => by
      constructor
      · rintro ⟨s, ⟨s0, hs0, rfl⟩, e⟩; exact ⟨s0, hs0, .dec e⟩
      · rintro ⟨⟨c, o⟩, hs, e⟩; cases e; exact ⟨_, ⟨_, hs, rfl⟩, ‹_›⟩
  | .swap p, sh, fam, h => (summ_sound p _ _ (swapS_sound h)).congr fun u _ x => by
      constructor
      · rintro ⟨s, ⟨s0, hs0, rfl⟩, e⟩; exact ⟨s0, hs0, .swap e⟩
      · rintro ⟨⟨c, o⟩, hs, e⟩; cases e; exact ⟨_, ⟨_, hs, rfl⟩, ‹_›⟩
  | .loop b p, sh, fam, h =>
    (summ_sound p _ _ (loopS_sound (summ_sound b) sh fam h)).congr fun u _ x => by
      constructor
      · rintro ⟨s, ⟨s0, hs0, hl⟩, e⟩; exact ⟨s0, hs0, Exec.loop_split.mpr ⟨s, hl, e⟩⟩
      · rintro ⟨s0, hs, e⟩
        obtain ⟨s, hl, hp⟩ := Exec.loop_split.mp e
        exact ⟨s, ⟨s0, hs, hl⟩, hp⟩

end Counters
