import Counters.Check

/-!
# Soundness of the checker: `checkDiv n p s = true → p never halts from s`
-/

namespace Counters

def fam0 (α : Nat) : Fam := fun u x => x = (u, α)

theorem fam0_holds (α : Nat) : Holds (.lin true α 0 1 1) (fam0 α) :=
  ⟨by omega, by omega, fun u => u, fun _ _ => rfl, fun u _ x => by simp [fam0, orient]⟩

theorem app_fam0 {b : Prog} {α u t} : app b (fam0 α) u t ↔ Exec b (u, α) t :=
  ⟨fun ⟨s, hs, h⟩ => by rw [hs] at h; exact h, fun h => ⟨_, rfl, h⟩⟩

theorem lin_exec {b : Prog} {α γ T K D} (h : Holds (.lin true γ T K D) (app b (fam0 α))) :
    0 < K ∧ 0 < D ∧ ∃ F, LinF T K D F ∧ ∀ x, T ≤ x → ∀ t, Exec b (x, α) t ↔ t = (F x, γ) := by
  obtain ⟨hK, hD, F, hF, hfam⟩ := h
  exact ⟨hK, hD, F, hF, fun x hx t => by rw [← app_fam0, hfam x hx t]; simp [orient]⟩

section
variable {b : Prog} {α : Nat} (ht : tailInfo b = some (false, α))
include ht

theorem snd_alpha {x t} (h : Exec b x t) : t = (t.1, α) := by
  have := tailInfo_sound ht h; simp [cellOf] at this; obtain ⟨a, c⟩ := t; simp at this ⊢; exact this

theorem div_cycle {v} (hp : Path b α (· ≠ 0) v v) : ∀ t, ¬ Exec (.loop b .nil) (v, α) t := by
  intro t
  apply Exec.loop_inv (fun s => s.2 = α ∧ Path b α (· ≠ 0) s.1 v)
  · rintro ⟨y, a⟩ ⟨-, hp⟩; exact hp.head
  · rintro ⟨y, a⟩ s' ⟨rfl, hy⟩ he
    have hs' := snd_alpha ht he
    cases hy with
    | one _ he' => cases he.det he'; exact ⟨rfl, hp⟩
    | cons _ he' hz => cases he.det he'; exact ⟨rfl, hz⟩
  · exact ⟨rfl, hp⟩

theorem div_shift {T K γ F} (hK : 0 < K) (hF : LinF T K K F)
    (hex : ∀ x, T ≤ x → ∀ t, Exec b (x, α) t ↔ t = (F x, γ)) {u v}
    (hp : Path b α (fun y => y ≠ 0 ∧ T ≤ y) u v) (huv : u < v) (hmod : (v - u) % K = 0) :
    ∀ t, ¬ Exec (.loop b .nil) (v, α) t := by
  intro t
  obtain ⟨m, hm⟩ : ∃ m, v - u = m * K := ⟨(v - u) / K, by
    have := Nat.div_add_mod (v - u) K; rw [hmod, Nat.mul_comm] at this; omega⟩
  have tr : ∀ y, T ≤ y → ∀ q, F (y + q * (v - u)) = F y + q * (v - u) := by
    intro y hy q
    rw [hm, ← Nat.mul_assoc, hF.add_mul (q * m) y hy]
  apply Exec.loop_inv (fun s => s.2 = α ∧ ∃ y0 q, s.1 = y0 + q * (v - u) ∧
    Path b α (fun y => y ≠ 0 ∧ T ≤ y) y0 v)
  · rintro ⟨y, a⟩ ⟨-, y0, q, rfl, hp⟩; have := hp.head.1; simp; omega
  · rintro ⟨y, a⟩ s' ⟨rfl, y0, q, rfl, hy⟩ he
    have hT := hy.head.2
    have hs' := snd_alpha ht he
    rw [hex _ (by omega), tr y0 hT q] at he
    subst he
    refine ⟨(Prod.mk.inj hs').2, ?_⟩
    cases hy with
    | one _ he' =>
      rw [hex y0 hT] at he'; simp at he'; obtain ⟨h1, -⟩ := he'
      refine ⟨u, q + 1, ?_, hp⟩
      rw [← h1, Nat.succ_mul]; omega
    | cons _ he' hz =>
      rw [hex y0 hT] at he'; simp at he'; obtain ⟨h1, -⟩ := he'
      exact ⟨_, q, by rw [h1], hz⟩
  · exact ⟨rfl, u, 1, by omega, hp⟩

theorem div_window {T K D γ F} (hK : 0 < K) (hKD : K ≤ D) (hF : LinF T K D F)
    (hex : ∀ x, T ≤ x → ∀ t, Exec b (x, α) t ↔ t = (F x, γ)) {v} (hv : v ≠ 0) (hT : T ≤ v)
    (hw : ∀ i < K, v + i < F (v + i)) : ∀ t, ¬ Exec (.loop b .nil) (v, α) t := by
  intro t
  have grow : ∀ x, v ≤ x → x < F x := by
    intro x hx
    have h1 := hw ((x - v) % K) (Nat.mod_lt _ hK)
    have h2 := hF.add_mul ((x - v) / K) (v + (x - v) % K) (by omega)
    have h3 := Nat.div_add_mod (x - v) K
    rw [Nat.mul_comm] at h3
    have h4 : (x - v) / K * K ≤ (x - v) / K * D := Nat.mul_le_mul_left _ hKD
    rw [show v + (x - v) % K + (x - v) / K * K = x by omega] at h2
    omega
  apply Exec.loop_inv (fun s => s.2 = α ∧ v ≤ s.1)
  · rintro ⟨y, a⟩ ⟨-, hy⟩; simp; omega
  · rintro ⟨y, a⟩ s' ⟨rfl, hy⟩ he
    have hs' := snd_alpha ht he
    rw [hex y (by simp at hy ⊢; omega)] at he
    subst he
    simp only at hy
    exact ⟨(Prod.mk.inj hs').2, Nat.le_of_lt (Nat.lt_of_le_of_lt hy (grow y hy))⟩
  · exact ⟨rfl, Nat.le_refl _⟩

theorem cert_div {Φ : Nat → Option State} {sh : Shape}
    (hΦ : ∀ v s, Φ v = some s → Exec b (v, α) s) (hsh : Holds sh (app b (fam0 α)))
    {hist v} (hc : ChainL b α hist v) (h0 : v ≠ 0)
    (hcert : (decide (v ∈ hist) || certA sh Φ v || certB sh hist v) = true) :
    ∀ t, ¬ Exec (.loop b .nil) (v, α) t := by
  intro t hl
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with (hrep | hA) | hB
  · exact div_cycle ht (chain_path hc v hrep) t hl
  · cases sh with
    | one => simp [certA] at hA
    | lin sc γ T K D =>
      cases sc
      · simp [certA] at hA
      · obtain ⟨hK, hD, F, hF, hex⟩ := lin_exec hsh
        simp only [certA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hA
        obtain ⟨⟨hKD, hT⟩, hw⟩ := hA
        refine div_window ht hK hKD hF hex h0 hT (fun i hi => ?_) t hl
        have := hw i hi
        split at this
        · rename_i s hs
          have he := hΦ _ _ hs
          rw [hex _ (by omega)] at he; subst he
          simpa using this
        · simp at this
  · cases sh with
    | one => simp [certB] at hB
    | lin sc γ T K D =>
      cases sc
      · simp [certB] at hB
      · obtain ⟨hK, hD, F, hF, hex⟩ := lin_exec hsh
        simp only [certB, Bool.and_eq_true, decide_eq_true_eq] at hB
        obtain ⟨⟨rfl, hT⟩, hs⟩ := hB
        obtain ⟨u, hp, huv, hmod⟩ := scan_path hc hs
        exact div_shift ht hK hF hex hp huv hmod t hl

theorem orbitCk_sound {Φ : Nat → Option State} {divB : Nat → Bool} {cont : Bool} {sh : Shape}
    (hΦ : ∀ v s, Φ v = some s → Exec b (v, α) s)
    (hdiv : ∀ v, divB v = true → ∀ t, ¬ Exec b (v, α) t)
    (hsh : Holds sh (app b (fam0 α))) :
    ∀ k hist v, ChainL b α hist v → orbitCk Φ divB cont sh k hist v = true →
      ∀ t, Exec (.loop b .nil) (v, α) t → cont = true := by
  intro k
  induction k with
  | zero =>
    intro hist v hc hk t hl
    unfold orbitCk at hk
    split_ifs at hk with h0 hcert
    · exact hk
    · exact absurd hl (cert_div ht hΦ hsh hc h0 hcert t)
  | succ k ih =>
    intro hist v hc hk t hl
    unfold orbitCk at hk
    split_ifs at hk with h0 hcert
    · exact hk
    · exact absurd hl (cert_div ht hΦ hsh hc h0 hcert t)
    · obtain ⟨s', hb, hl'⟩ := (Exec.loop_unfold h0).mp hl
      dsimp only at hk
      split at hk
      · rename_i hn
        exact absurd hb (hdiv v hk s')
      · rename_i s hs
        have hb' := hΦ v s hs
        cases hb.det hb'
        have e := snd_alpha ht hb'
        rw [e] at hb' hl'
        exact ih (v :: hist) s'.1 ⟨h0, hb', hc⟩ hk t hl'

end

theorem checkDiv_sound (n : Nat) : ∀ (p : Prog) (s : State), checkDiv n p s = true → ∀ t, ¬ Exec p s t := by
  intro p
  induction p with
  | nil => intro s h; simp [checkDiv] at h
  | inc p ih => rintro ⟨c, o⟩ h t e; cases e; exact ih _ h t ‹_›
  | dec p ih => rintro ⟨c, o⟩ h t e; cases e; exact ih _ h t ‹_›
  | swap p ih => rintro ⟨c, o⟩ h t e; cases e; exact ih _ h t ‹_›
  | loop b p ihb ihp =>
    rintro ⟨c, o⟩ h t e
    obtain ⟨s', hl, hp⟩ := Exec.loop_split.mp e
    simp only [checkDiv] at h
    split_ifs at h with hc
    · subst hc
      cases Exec.loop_zero_iff.mp hl
      exact ihp _ h t hp
    · split at h
      · rename_i ht
        have hf : ∀ s, Exec b s (slf (sl b) s) := fun s => (exec_sl (tailInfo_none ht)).mpr rfl
        exact ihp s' (innerCk_sound hf n [] (c, o) (by simp) h s' hl) t hp
      · rename_i α ht
        split at h
        · rename_i hn
          obtain ⟨s1, hb, -⟩ := (Exec.loop_unfold hc).mp hl
          exact ihb _ h s1 hb
        · rename_i s1 hs1
          have hb := evalN_sound hs1
          split_ifs at h with hα
          · rw [loop_alpha_zero ht hα (by simpa using hc)] at hl
            cases hl.det hb
            exact ihp _ h t hp
          · exact loop_alpha_pos ht hα (by simpa using hc) hl
      · rename_i α ht
        split at h
        · rename_i hn
          obtain ⟨s1, hb, -⟩ := (Exec.loop_unfold hc).mp hl
          exact ihb _ h s1 hb
        · rename_i s1 hs1
          have hb := evalN_sound hs1
          obtain ⟨s2, hb2, hl2⟩ := (Exec.loop_unfold hc).mp hl
          cases hb2.det hb
          have e1 := snd_alpha ht hb
          rw [e1] at hl2
          have hcont := orbitCk_sound ht (fun v s hs => evalN_sound hs)
            (fun v hv t => ihb _ hv t) (summ_sound b _ _ (fam0_holds α)) n [] s1.1 trivial h s' hl2
          rw [loop_forget ht (by simpa using hc) hl] at hp
          exact ihp _ hcont t hp

end Counters
