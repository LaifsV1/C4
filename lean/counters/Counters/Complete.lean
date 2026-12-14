import Counters.CheckSound
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

/-!
# Completeness: every run that never halts is caught by `checkDiv` for all large fuel
-/

namespace Counters

def Ev (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n

theorem Ev.and {P Q : Nat → Prop} (hP : Ev P) (hQ : Ev Q) : Ev (fun n => P n ∧ Q n) := by
  obtain ⟨N1, h1⟩ := hP; obtain ⟨N2, h2⟩ := hQ
  exact ⟨N1 + N2, fun n hn => ⟨h1 n (by omega), h2 n (by omega)⟩⟩

theorem Ev.mono {P Q : Nat → Prop} (hP : Ev P) (h : ∀ n, P n → Q n) : Ev Q :=
  let ⟨N, hN⟩ := hP; ⟨N, fun n hn => h n (hN n hn)⟩

theorem Ev.ge (N : Nat) : Ev (fun n => N ≤ n) := ⟨N, fun _ h => h⟩

theorem Ev.fin {P : Nat → Nat → Prop} : ∀ j, (∀ i < j, Ev (P i)) → Ev (fun n => ∀ i < j, P i n)
  | 0, _ => ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, h => by
    obtain ⟨N1, h1⟩ := Ev.fin j (fun i hi => h i (by omega))
    obtain ⟨N2, h2⟩ := h j (by omega)
    refine ⟨N1 + N2, fun n hn i hi => ?_⟩
    by_cases hij : i < j
    · exact h1 n (by omega) i hij
    · obtain rfl : i = j := by omega
      exact h2 n (by omega)

theorem evalN_ev {p s t} (h : Exec p s t) : Ev (fun n => evalN n p s = some t) := by
  obtain ⟨N, hN⟩ := evalN_complete h
  exact ⟨N, fun n hn => evalN_mono hN hn⟩

/-- The first `m` values of a sequence, most recent first. -/
def histI {β} (g : Nat → β) : Nat → List β
  | 0 => []
  | m + 1 => g m :: histI g m

theorem mem_histI {β} (g : Nat → β) {i m} (h : i < m) : g i ∈ histI g m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [histI, List.mem_cons]
    by_cases him : i = m
    · left; rw [him]
    · right; exact ih (by omega)

theorem mem_histI' {β} {g : Nat → β} {m x} (h : x ∈ histI g m) : ∃ i < m, g i = x := by
  induction m with
  | zero => simp [histI] at h
  | succ m ih =>
    simp only [histI, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨m, by omega, rfl⟩
    · obtain ⟨i, hi, e⟩ := ih h; exact ⟨i, by omega, e⟩

/-! ## Innermost loops -/

theorem innerCk_halt {b : Prog} {r : Cl × Cl × Bool} (hf : ∀ s, Exec b s (slf r s))
    {cont : State → Bool} :
    ∀ k s hist fuel, ((slf r)^[k] s).1 = 0 → (∀ j < k, ((slf r)^[j] s).1 ≠ 0) → k ≤ fuel →
      (∀ h ∈ hist, ∃ i, 0 < i ∧ (slf r)^[i] h = s ∧ ∀ l < i, ((slf r)^[l] h).1 ≠ 0) →
      innerCk (slf r) cont fuel hist s = cont ((slf r)^[k] s) := by
  intro k
  induction k with
  | zero =>
    intro s hist fuel hk _ _ _
    simp only [Function.iterate_zero, id] at hk ⊢
    unfold innerCk; rw [if_pos hk]
  | succ k ih =>
    intro s hist fuel hk hj hfuel hinv
    have h0 : s.1 ≠ 0 := by simpa using hj 0 (by omega)
    have hhalt : Exec (.loop b .nil) s ((slf r)^[k + 1] s) := (loop_runs hf).mpr ⟨k + 1, rfl, hk, hj⟩
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold innerCk
    rw [if_neg h0]
    have hany : (hist.any fun h => decide (h.1 ≤ s.1 ∧ h.2 ≤ s.2)) = false := by
      by_contra hc
      simp only [Bool.not_eq_false, List.any_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h, hh, hle1, hle2⟩ := hc
      obtain ⟨i, hi, rfl, hnz⟩ := hinv h hh
      exact inner_dickson hf hi hnz hle1 hle2 _ hhalt
    rw [hany]
    simp only [Bool.false_eq_true, if_false]
    rw [Function.iterate_succ_apply]
    refine ih (slf r s) (s :: hist) fuel (by simpa [Function.iterate_succ_apply] using hk)
      (fun j hj' => by simpa [Function.iterate_succ_apply] using hj (j + 1) (by omega)) (by omega) ?_
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨1, by omega, rfl, fun l hl => by obtain rfl : l = 0 := (by omega); simpa using h0⟩
    · obtain ⟨i, hi, he, hnz⟩ := hinv h hh
      refine ⟨i + 1, by omega, by rw [Function.iterate_succ_apply', he], fun l hl => ?_⟩
      by_cases hli : l < i
      · exact hnz l hli
      · obtain rfl : l = i := by omega
        rw [he]; exact h0

theorem innerCk_div {r : Cl × Cl × Bool} {cont : State → Bool} {s0 : State} {i j : Nat}
    (hij : i < j) (hnz : ∀ l, ((slf r)^[l] s0).1 ≠ 0)
    (hle1 : ((slf r)^[i] s0).1 ≤ ((slf r)^[j] s0).1) (hle2 : ((slf r)^[i] s0).2 ≤ ((slf r)^[j] s0).2) :
    ∀ fuel, j ≤ fuel → innerCk (slf r) cont fuel [] s0 = true := by
  have key : ∀ d m, m + d = j → ∀ fuel, d ≤ fuel →
      innerCk (slf r) cont fuel (histI (fun l => (slf r)^[l] s0) m) ((slf r)^[m] s0) = true := by
    intro d
    induction d with
    | zero =>
      intro m hm fuel _
      obtain rfl : m = j := by omega
      unfold innerCk
      rw [if_neg (hnz _)]
      have : (histI (fun l => (slf r)^[l] s0) m).any
          (fun h => decide (h.1 ≤ ((slf r)^[m] s0).1 ∧ h.2 ≤ ((slf r)^[m] s0).2)) = true := by
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨_, mem_histI _ hij, hle1, hle2⟩
      rw [this]; rfl
    | succ d ih =>
      intro m hm fuel hfuel
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold innerCk
      rw [if_neg (hnz _)]
      split_ifs
      · rfl
      · have := ih (m + 1) (by omega) fuel (by omega)
        simpa [histI, Function.iterate_succ_apply'] using this
  intro fuel hf
  simpa [histI] using key j 0 (by omega) fuel hf

/-! ## Orbits -/

section
variable {b : Prog} {α : Nat}

theorem chain_histI {w : Nat → Nat} :
    ∀ m, (∀ i < m, w i ≠ 0 ∧ Exec b (w i, α) (w (i + 1), α)) → ChainL b α (histI w m) (w m)
  | 0, _ => trivial
  | m + 1, h => ⟨(h m (by omega)).1, (h m (by omega)).2, chain_histI m (fun i hi => h i (by omega))⟩

theorem orbit_true {Φ : Nat → Option State} {divB : Nat → Bool} {cont : Bool} {sh : Shape}
    (w : Nat → Nat) (j : Nat) (hw0 : ∀ i ≤ j, w i ≠ 0)
    (hΦ : ∀ i < j, Φ (w i) = some (w (i + 1), α))
    (hend : (decide (w j ∈ histI w j) || certA sh Φ (w j) || certB sh (histI w j) (w j)) = true ∨
      (Φ (w j) = none ∧ divB (w j) = true)) :
    ∀ fuel, j + 1 ≤ fuel → orbitCk Φ divB cont sh fuel [] (w 0) = true := by
  have key : ∀ d m, m + d = j → ∀ fuel, d + 1 ≤ fuel →
      orbitCk Φ divB cont sh fuel (histI w m) (w m) = true := by
    intro d
    induction d with
    | zero =>
      intro m hm fuel hfuel
      subst hm
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold orbitCk
      rw [if_neg (hw0 _ (by omega))]
      split_ifs with hc
      · rfl
      · rcases hend with h | ⟨h1, h2⟩
        · exact absurd h hc
        · simp only [Nat.add_zero] at h1 h2 ⊢; rw [h1]; exact h2
    | succ d ih =>
      intro m hm fuel hfuel
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold orbitCk
      rw [if_neg (hw0 _ (by omega))]
      split_ifs with hc
      · rfl
      · dsimp only
        rw [hΦ m (by omega)]
        exact ih (m + 1) (by omega) fuel (by omega)
  intro fuel hf
  simpa [histI] using key j 0 (by omega) fuel hf

variable (ht : tailInfo b = some (false, α))
include ht

theorem orbit_loop {w : Nat → Nat} {N : Nat} (hN : w N = 0)
    (hw : ∀ i < N, w i ≠ 0 ∧ Exec b (w i, α) (w (i + 1), α)) :
    ∀ m ≤ N, Exec (.loop b .nil) (w m, α) (0, α) := by
  have key : ∀ d m, m + d = N → Exec (.loop b .nil) (w m, α) (0, α) := by
    intro d
    induction d with
    | zero => intro m hm; obtain rfl : m = N := by omega
              rw [hN]; exact Exec.loop_zero_iff.mpr rfl
    | succ d ih =>
      intro m hm
      exact (Exec.loop_unfold (hw m (by omega)).1).mpr ⟨_, (hw m (by omega)).2, ih (m + 1) (by omega)⟩
  intro m hm; exact key (N - m) m (by omega)

theorem orbit_halt {Φ : Nat → Option State} {divB : Nat → Bool} {cont : Bool} {sh : Shape}
    (hΦs : ∀ v s, Φ v = some s → Exec b (v, α) s) (hsh : Holds sh (app b (fam0 α)))
    (w : Nat → Nat) (N : Nat) (hN : w N = 0)
    (hw : ∀ i < N, w i ≠ 0 ∧ Exec b (w i, α) (w (i + 1), α))
    (hΦ : ∀ i < N, Φ (w i) = some (w (i + 1), α)) :
    ∀ fuel, N ≤ fuel → orbitCk Φ divB cont sh fuel [] (w 0) = cont := by
  have key : ∀ d m, m + d = N → ∀ fuel, d ≤ fuel →
      orbitCk Φ divB cont sh fuel (histI w m) (w m) = cont := by
    intro d
    induction d with
    | zero =>
      intro m hm fuel _
      obtain rfl : m = N := by omega
      unfold orbitCk; rw [if_pos hN]
    | succ d ih =>
      intro m hm fuel hfuel
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have h0 := (hw m (by omega)).1
      unfold orbitCk
      rw [if_neg h0]
      split_ifs with hc
      · exact absurd (orbit_loop ht hN hw m (by omega))
          (cert_div ht hΦs hsh (chain_histI m (fun i hi => hw i (by omega))) h0 hc _)
      · dsimp only
        rw [hΦ m (by omega)]
        exact ih (m + 1) (by omega) fuel (by omega)
  intro fuel hf
  simpa [histI] using key N 0 (by omega) fuel hf

end

/-! ## The classical part: an infinite orbit is eventually certified -/

theorem eventually_ge {w : Nat → Nat} (hw : Function.Injective w) (B : Nat) :
    ∃ M, ∀ i, M ≤ i → B ≤ w i := by
  have hfin : (w ⁻¹' Set.Iio B).Finite := (Set.finite_Iio B).preimage hw.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun i hi => ?_⟩
  by_contra h
  have := hM (show i ∈ w ⁻¹' Set.Iio B by simp; omega)
  omega

theorem not_bounded {w : Nat → Nat} (hw : Function.Injective w) (M B : Nat)
    (h : ∀ i, M ≤ i → w i ≤ B) : False := by
  obtain ⟨i, hi⟩ := eventually_ge hw (B + 1)
  have := h (M + i) (by omega); have := hi (M + i) (by omega); omega

theorem scan_complete {w : Nat → Nat} {T K v a : Nat} (hT : ∀ i, a ≤ i → T ≤ w i)
    (hv : w a < v) (hm : (v - w a) % K = 0) : ∀ m, a < m → scanB T K v (histI w m) = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    simp only [histI, scanB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨hT m (by omega), ?_⟩
    by_cases hma : m = a
    · subst hma; left; exact ⟨hv, hm⟩
    · right; exact scan_complete hT hv hm m (by omega)

section
variable {b : Prog} {α : Nat} (ht : tailInfo b = some (false, α))
include ht

theorem exists_cert (w : Nat → Nat) (hw : ∀ i, w i ≠ 0 ∧ Exec b (w i, α) (w (i + 1), α)) :
    ∃ j, Ev (fun n => (decide (w j ∈ histI w j) ||
      certA (summ b (.lin true α 0 1 1)) (fun v => evalN n b (v, α)) (w j) ||
      certB (summ b (.lin true α 0 1 1)) (histI w j) (w j)) = true) := by
  by_cases hrep : ∃ i j, i < j ∧ w i = w j
  · obtain ⟨i, j, hij, he⟩ := hrep
    refine ⟨j, ⟨0, fun n _ => ?_⟩⟩
    have := mem_histI w hij
    rw [he] at this
    simp [this]
  have winj : Function.Injective w := by
    intro i j he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hrep ⟨i, j, h, he⟩
    · exact hrep ⟨j, i, h, he.symm⟩
  have hsh := summ_sound b _ _ (fam0_holds α)
  generalize summ b (.lin true α 0 1 1) = Ψ at hsh ⊢
  cases Ψ with
  | one T =>
    exfalso
    obtain ⟨M, hM⟩ := eventually_ge winj T
    have := hsh (w M) (w (M + 1)) _ _ (hM M (by omega)) (hM (M + 1) (by omega))
      (app_fam0.mpr (hw M).2) (app_fam0.mpr (hw (M + 1)).2)
    simp only [Prod.mk.injEq, and_true] at this
    exact absurd (winj this) (by omega)
  | lin sc γ T K D =>
    cases sc with
    | false =>
      exfalso
      obtain ⟨hK, hD, F, hF, hfam⟩ := hsh
      have e1 := snd_alpha ht (app_fam0.mp ((hfam T (Nat.le_refl _) _).mpr rfl))
      have e2 := snd_alpha ht (app_fam0.mp ((hfam (T + K) (by omega) _).mpr rfl))
      simp [orient] at e1 e2
      have := hF T (Nat.le_refl _)
      omega
    | true =>
      obtain ⟨hK, hD, F, hF, hex⟩ := lin_exec hsh
      obtain ⟨M0, hM0⟩ := eventually_ge winj T
      have step : ∀ i, M0 ≤ i → w (i + 1) = F (w i) := by
        intro i hi
        have := (hex (w i) (hM0 i hi) _).mp (hw i).2
        simp only [Prod.mk.injEq] at this; exact this.1
      rcases Nat.lt_trichotomy K D with hKD | rfl | hKD
      · -- slope > 1: the window certificate
        have grow : ∀ x, T + (T + K) * K ≤ x → x < F x := by
          intro x hx
          have h3 := Nat.div_add_mod (x - T) K
          rw [Nat.mul_comm] at h3
          have hq : T + K ≤ (x - T) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
          have h2 := hF.add_mul ((x - T) / K) (T + (x - T) % K) (by omega)
          rw [show T + (x - T) % K + (x - T) / K * K = x by omega] at h2
          have h4 : (x - T) / K * (K + 1) ≤ (x - T) / K * D := Nat.mul_le_mul_left _ hKD
          rw [Nat.mul_succ] at h4
          have := Nat.mod_lt (x - T) hK
          omega
        obtain ⟨ME, hME⟩ := eventually_ge winj (T + (T + K) * K)
        refine ⟨M0 + ME, ?_⟩
        have hj := hME (M0 + ME) (by omega)
        have hev := Ev.fin (P := fun i n => evalN n b (w (M0 + ME) + i, α) =
            some (F (w (M0 + ME) + i), γ)) K (fun i _ =>
          evalN_ev ((hex _ (by omega) _).mpr rfl))
        refine hev.mono fun n hn => ?_
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; right
        simp only [certA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨by omega, by omega⟩, fun i hi => ?_⟩
        rw [hn i hi]
        simpa using grow _ (by omega)
      · -- slope 1: a residue class with a larger later value
        have hinf : ∃ r < K, {i | M0 ≤ i ∧ w i % K = r}.Infinite := by
          by_contra hno
          simp only [not_exists, not_and, Set.not_infinite] at hno
          have hfin : {i | M0 ≤ i}.Finite := by
            refine (Set.Finite.biUnion (Set.finite_Iio K) (fun r hr => hno r hr)).subset ?_
            intro i hi
            simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Iio]
            exact ⟨w i % K, Nat.mod_lt _ hK, hi, rfl⟩
          obtain ⟨M, hM⟩ := hfin.bddAbove
          have := hM (show M0 + M + 1 ∈ {i | M0 ≤ i} by simp only [Set.mem_setOf_eq]; omega)
          omega
        obtain ⟨r, -, hr⟩ := hinf
        obtain ⟨a, ha⟩ := hr.nonempty
        have hfin2 : ({i | i ≤ a} ∪ w ⁻¹' Set.Iic (w a)).Finite :=
          (Set.finite_Iic a).union ((Set.finite_Iic (w a)).preimage winj.injOn)
        obtain ⟨c, hc⟩ := (hr.sdiff hfin2).nonempty
        simp only [Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_union, Set.mem_preimage, Set.mem_Iic,
          not_or, not_le] at hc ha
        obtain ⟨⟨hc0, hcr⟩, hca, hcw⟩ := hc
        refine ⟨c, ⟨0, fun n _ => ?_⟩⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        simp only [certB, Bool.and_eq_true, decide_eq_true_eq, true_and]
        refine ⟨hM0 c hc0, scan_complete (a := a) (fun i hi => hM0 i (by omega)) hcw ?_ c hca⟩
        exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hcr, ha.2])
      · -- slope < 1: the orbit stays bounded, impossible for an injective sequence
        exfalso
        let C := (Finset.range K).sup (fun r => F (T + r))
        have shrink : ∀ x, T + (C + 1) * K ≤ x → F x < x := by
          intro x hx
          have h3 := Nat.div_add_mod (x - T) K
          rw [Nat.mul_comm] at h3
          have hq : C + 1 ≤ (x - T) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
          have h2 := hF.add_mul ((x - T) / K) (T + (x - T) % K) (by omega)
          rw [show T + (x - T) % K + (x - T) / K * K = x by omega] at h2
          have hC : F (T + (x - T) % K) ≤ C :=
            Finset.le_sup (f := fun r => F (T + r)) (Finset.mem_range.mpr (Nat.mod_lt _ hK))
          have h4 : (x - T) / K * (D + 1) ≤ (x - T) / K * K := Nat.mul_le_mul_left _ hKD
          rw [Nat.mul_succ] at h4
          omega
        let E := T + (C + 1) * K
        let B := w M0 + E + (Finset.range E).sup F
        refine not_bounded winj M0 B fun i hi => ?_
        induction i, hi using Nat.le_induction with
        | base => simp only [B]; omega
        | succ i hi ih =>
          rw [step i hi]
          by_cases hx : E ≤ w i
          · have := shrink (w i) hx; omega
          · have : F (w i) ≤ (Finset.range E).sup F :=
              Finset.le_sup (f := F) (Finset.mem_range.mpr (by omega))
            simp only [B]; omega

end

/-! ## Completeness of `checkDiv` -/

theorem checkDiv_complete : ∀ (p : Prog) (s : State), (∀ t, ¬ Exec p s t) →
    Ev (fun n => checkDiv n p s = true) := by
  intro p
  induction p with
  | nil => intro s hd; exact absurd (.nil s) (hd s)
  | inc p ih => rintro ⟨c, o⟩ hd; exact ih _ (fun t h => hd t (.inc h))
  | dec p ih => rintro ⟨c, o⟩ hd; exact ih _ (fun t h => hd t (.dec h))
  | swap p ih => rintro ⟨c, o⟩ hd; exact ih _ (fun t h => hd t (.swap h))
  | loop b p ihb ihp =>
    rintro ⟨c, o⟩ hd
    by_cases hc : c = 0
    · subst hc
      exact (ihp _ (fun t h => hd t (.skip h))).mono fun n h => by simp [checkDiv, h]
    -- the loop's continuation: diverges from wherever the loop stops
    have hcont : ∀ s', Exec (.loop b .nil) (c, o) s' → ∀ t, ¬ Exec p s' t :=
      fun s' hl t hp => hd t (Exec.loop_split.mpr ⟨s', hl, hp⟩)
    -- the body diverges at the start
    by_cases hb : ∃ s1, Exec b (c, o) s1
    swap
    · have hbd : ∀ t, ¬ Exec b (c, o) t := fun t h => hb ⟨t, h⟩
      refine (ihb _ hbd).mono fun n h => ?_
      have hn := evalN_none_of_not (n := n) hbd
      simp only [checkDiv, if_neg hc]
      split
      · rename_i ht
        have hf : ∀ s, Exec b s (slf (sl b) s) := fun s => (exec_sl (tailInfo_none ht)).mpr rfl
        exact absurd (hf _) (hbd _)
      · rw [hn]; exact h
      · rw [hn]; exact h
    obtain ⟨s1, hb⟩ := hb
    rcases ht : tailInfo b with _ | ⟨_ | _, α⟩
    · -- innermost loop
      have hf : ∀ s, Exec b s (slf (sl b) s) := fun s => (exec_sl (tailInfo_none ht)).mpr rfl
      have unfold_eq : ∀ n, checkDiv n (.loop b p) (c, o) =
          innerCk (slf (sl b)) (fun t => checkDiv n p t) n [] (c, o) := by
        intro n; simp [checkDiv, hc, ht]
      by_cases hl : ∃ s', Exec (.loop b .nil) (c, o) s'
      · obtain ⟨s', hl⟩ := hl
        obtain ⟨k, rfl, hk, hj⟩ := (loop_runs hf).mp hl
        refine ((ihp _ (hcont _ hl)).and (Ev.ge k)).mono fun n ⟨h1, h2⟩ => ?_
        rw [unfold_eq, innerCk_halt hf k (c, o) [] n hk hj h2 (by simp)]
        exact h1
      · have hnz : ∀ l, ((slf (sl b))^[l] (c, o)).1 ≠ 0 := by
          intro l hl0
          apply hl
          let P := fun l => ((slf (sl b))^[l] (c, o)).1 = 0
          have hex : ∃ l, P l := ⟨l, hl0⟩
          refine ⟨_, (loop_runs hf).mpr ⟨Nat.find hex, rfl, Nat.find_spec hex, fun j hj => ?_⟩⟩
          exact Nat.find_min hex hj
        obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := Nat × Nat)
          (fun l => (slf (sl b))^[l] (c, o))
        refine (Ev.ge j).mono fun n hn => ?_
        rw [unfold_eq]
        exact innerCk_div hij hnz hle.1 hle.2 n hn
    · -- forgetful loop
      classical
      have hb1 := evalN_ev hb
      have e1 := snd_alpha ht hb
      have unfold_eq : ∀ n, evalN n b (c, o) = some s1 → checkDiv n (.loop b p) (c, o) =
          orbitCk (fun v => evalN n b (v, α)) (fun v => checkDiv n b (v, α))
            (checkDiv n p (0, α)) (summ b (.lin true α 0 1 1)) n [] s1.1 := by
        intro n hn; simp [checkDiv, hc, ht, hn]
      have hsh := summ_sound b _ _ (fam0_holds α)
      have hφ : ∀ v, ∃ y, (∃ s, Exec b (v, α) s) → Exec b (v, α) (y, α) := by
        intro v
        by_cases h : ∃ s, Exec b (v, α) s
        · obtain ⟨s, hs⟩ := h
          exact ⟨s.1, fun _ => by rw [← snd_alpha ht hs]; exact hs⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      choose φ hφ using hφ
      let w : Nat → Nat := fun i => φ^[i] s1.1
      have hw0 : w 0 = s1.1 := rfl
      have hws : ∀ i, w (i + 1) = φ (w i) := fun i => Function.iterate_succ_apply' _ _ _
      have hloop1 : ∀ t, Exec (.loop b .nil) (c, o) t ↔ Exec (.loop b .nil) (s1.1, α) t := by
        intro t
        rw [Exec.loop_unfold hc]
        constructor
        · rintro ⟨s, hs, hl⟩; cases hs.det hb; rwa [e1] at hl
        · intro hl; exact ⟨s1, hb, by rwa [e1]⟩
      let good := fun i => w i ≠ 0 ∧ ∃ s, Exec b (w i, α) s
      have hstep : ∀ i, good i → Exec b (w i, α) (w (i + 1), α) := fun i h => by
        rw [hws]; exact hφ _ h.2
      by_cases hall : ∀ i, good i
      · -- infinite orbit
        obtain ⟨j, hj⟩ := exists_cert ht w (fun i => ⟨(hall i).1, hstep i (hall i)⟩)
        have hΦ := Ev.fin (P := fun i n => evalN n b (w i, α) = some (w (i + 1), α)) j
          (fun i _ => evalN_ev (hstep i (hall i)))
        refine (((hΦ.and hj).and hb1).and (Ev.ge (j + 1))).mono fun n ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ?_
        rw [unfold_eq n h3, ← hw0]
        exact orbit_true w j (fun i _ => (hall i).1) h1 (Or.inl h2) n h4
      · push Not at hall
        let N := Nat.find hall
        have hN : ¬ good N := Nat.find_spec hall
        have hlt : ∀ i < N, good i := fun i hi => by
          have := Nat.find_min hall hi; simpa [good] using this
        have hΦ := Ev.fin (P := fun i n => evalN n b (w i, α) = some (w (i + 1), α)) N
          (fun i hi => evalN_ev (hstep i (hlt i hi)))
        by_cases hwN : w N = 0
        · -- the orbit reaches 0: the loop stops at (0, α), and the rest diverges
          have hw : ∀ i < N, w i ≠ 0 ∧ Exec b (w i, α) (w (i + 1), α) :=
            fun i hi => ⟨(hlt i hi).1, hstep i (hlt i hi)⟩
          have hl : Exec (.loop b .nil) (c, o) (0, α) :=
            (hloop1 _).mpr (by rw [← hw0]; exact orbit_loop ht hwN hw 0 (by omega))
          refine ((((ihp _ (hcont _ hl)).and hΦ).and hb1).and (Ev.ge N)).mono
            fun n ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ?_
          rw [unfold_eq n h3, ← hw0,
            orbit_halt ht (fun v s hs => evalN_sound hs) hsh w N hwN hw h2 n h4]
          exact h1
        · -- the body diverges at step N
          have hbd : ∀ t, ¬ Exec b (w N, α) t := fun t h => hN ⟨hwN, t, h⟩
          refine (((ihb _ hbd).and hΦ).and (hb1.and (Ev.ge (N + 1)))).mono
            fun n ⟨⟨h1, h2⟩, h3, h4⟩ => ?_
          rw [unfold_eq n h3, ← hw0]
          refine orbit_true w N (fun i hi => ?_) h2 (Or.inr ⟨evalN_none_of_not hbd, h1⟩) n h4
          rcases Nat.lt_or_ge i N with h | h
          · exact (hlt i h).1
          · obtain rfl : i = N := by omega
            exact hwN
    · -- the body leaves α in the tested cell
      have hb1 := evalN_ev hb
      by_cases hα : α = 0
      · have hl : Exec (.loop b .nil) (c, o) s1 := (loop_alpha_zero ht hα (by simpa using hc)).mpr hb
        refine ((ihp _ (hcont _ hl)).and hb1).mono fun n ⟨h1, h2⟩ => ?_
        simp [checkDiv, hc, ht, h2, hα, h1]
      · refine hb1.mono fun n h2 => ?_
        simp [checkDiv, hc, ht, h2, hα]

end Counters
