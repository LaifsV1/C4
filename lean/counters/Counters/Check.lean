import Counters.SummSound

/-!
# A fuel-bounded checker for "never halts", and its soundness
-/

namespace Counters

/-- Innermost loop: run passes; stop with `true` if some earlier state is `≤` the current one. -/
def innerCk (f : State → State) (cont : State → Bool) : Nat → List State → State → Bool
  | k, hist, s =>
    if s.1 = 0 then cont s
    else if hist.any (fun h => decide (h.1 ≤ s.1 ∧ h.2 ≤ s.2)) then true
    else match k with
      | 0 => false
      | k + 1 => innerCk f cont k (s :: hist) (f s)

def scanB (T K v : Nat) : List Nat → Bool
  | [] => false
  | u :: h => decide (T ≤ u) && (decide (u < v ∧ (v - u) % K = 0) || scanB T K v h)

def certA (sh : Shape) (Φ : Nat → Option State) (v : Nat) : Bool :=
  match sh with
  | .lin true _ T K D => decide (K ≤ D ∧ T ≤ v) &&
      (List.range K).all (fun i => match Φ (v + i) with
        | some s => decide (v + i < s.1)
        | none => false)
  | _ => false

def certB (sh : Shape) (hist : List Nat) (v : Nat) : Bool :=
  match sh with
  | .lin true _ T K D => decide (D = K ∧ T ≤ v) && scanB T K v hist
  | _ => false

/-- Loop that forgets: follow the orbit `v ↦ Φ v`. -/
def orbitCk (Φ : Nat → Option State) (divB : Nat → Bool) (cont : Bool) (sh : Shape) :
    Nat → List Nat → Nat → Bool
  | k, hist, v =>
    if v = 0 then cont
    else if decide (v ∈ hist) || certA sh Φ v || certB sh hist v then true
    else match k with
      | 0 => false
      | k + 1 => match Φ v with
        | none => divB v
        | some s => orbitCk Φ divB cont sh k (v :: hist) s.1

def checkDiv (n : Nat) : Prog → State → Bool
  | .nil, _ => false
  | .inc p, (c, o) => checkDiv n p (c + 1, o)
  | .dec p, (c, o) => checkDiv n p (c - 1, o)
  | .swap p, (c, o) => checkDiv n p (o, c)
  | .loop b p, (c, o) =>
    if c = 0 then checkDiv n p (0, o)
    else match tailInfo b with
      | none => innerCk (slf (sl b)) (fun t => checkDiv n p t) n [] (c, o)
      | some (true, α) =>
        match evalN n b (c, o) with
        | none => checkDiv n b (c, o)
        | some s1 => if α = 0 then checkDiv n p s1 else true
      | some (false, α) =>
        match evalN n b (c, o) with
        | none => checkDiv n b (c, o)
        | some s1 => orbitCk (fun v => evalN n b (v, α)) (fun v => checkDiv n b (v, α))
            (checkDiv n p (0, α)) (summ b (.lin true α 0 1 1)) n [] s1.1

/-! ## Innermost loops -/

theorem slf_mono (r : Cl × Cl × Bool) {s s' : State} (h1 : s.1 ≤ s'.1) (h2 : s.2 ≤ s'.2) :
    (slf r s).1 ≤ (slf r s').1 ∧ (slf r s).2 ≤ (slf r s').2 := by
  obtain ⟨P, Q, par⟩ := r
  cases par <;> simp [slf] <;> exact ⟨Cl.ap_mono _ ‹_›, Cl.ap_mono _ ‹_›⟩

theorem inner_dickson {b : Prog} {r : Cl × Cl × Bool} (hf : ∀ s, Exec b s (slf r s))
    {h : State} {i : Nat} (hi : 0 < i) (hnz : ∀ l < i, ((slf r)^[l] h).1 ≠ 0)
    (hle1 : h.1 ≤ ((slf r)^[i] h).1) (hle2 : h.2 ≤ ((slf r)^[i] h).2) :
    ∀ t, ¬ Exec (.loop b .nil) ((slf r)^[i] h) t := by
  intro t
  apply Exec.loop_inv (fun x => ∃ l < i, ((slf r)^[l] h).1 ≤ x.1 ∧ ((slf r)^[l] h).2 ≤ x.2)
  · rintro x ⟨l, hl, h1, -⟩
    have := hnz l hl; omega
  · rintro x x' ⟨l, hl, h1, h2⟩ hx
    cases (hf x).det hx
    have m := slf_mono r h1 h2
    rw [← Function.iterate_succ_apply' (slf r) l h] at m
    by_cases hl' : l + 1 < i
    · exact ⟨l + 1, hl', m⟩
    · obtain rfl : l + 1 = i := by omega
      exact ⟨0, hi, Nat.le_trans hle1 m.1, Nat.le_trans hle2 m.2⟩
  · exact ⟨0, hi, by simpa using hle1, by simpa using hle2⟩

theorem innerCk_sound {b : Prog} {r : Cl × Cl × Bool} (hf : ∀ s, Exec b s (slf r s))
    {cont : State → Bool} :
    ∀ k hist s, (∀ h ∈ hist, ∃ i, 0 < i ∧ (slf r)^[i] h = s ∧ ∀ l < i, ((slf r)^[l] h).1 ≠ 0) →
      innerCk (slf r) cont k hist s = true → ∀ t, Exec (.loop b .nil) s t → cont t = true := by
  intro k
  induction k with
  | zero =>
    intro hist s hinv hk t ht
    unfold innerCk at hk
    split_ifs at hk with h0 h1
    · obtain ⟨c, o⟩ := s; simp at h0; subst h0
      rw [Exec.loop_zero_iff.mp ht]; exact hk
    · simp only [List.any_eq_true, decide_eq_true_eq] at h1
      obtain ⟨h, hh, hle1, hle2⟩ := h1
      obtain ⟨i, hi, rfl, hnz⟩ := hinv h hh
      exact absurd ht (inner_dickson hf hi hnz hle1 hle2 t)
  | succ k ih =>
    intro hist s hinv hk t ht
    unfold innerCk at hk
    split_ifs at hk with h0 h1
    · obtain ⟨c, o⟩ := s; simp at h0; subst h0
      rw [Exec.loop_zero_iff.mp ht]; exact hk
    · simp only [List.any_eq_true, decide_eq_true_eq] at h1
      obtain ⟨h, hh, hle1, hle2⟩ := h1
      obtain ⟨i, hi, rfl, hnz⟩ := hinv h hh
      exact absurd ht (inner_dickson hf hi hnz hle1 hle2 t)
    · refine ih (s :: hist) (slf r s) ?_ hk t ?_
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact ⟨1, by omega, rfl, fun l hl => by obtain rfl : l = 0 := (by omega); simpa using h0⟩
        · obtain ⟨i, hi, he, hnz⟩ := hinv h hh
          refine ⟨i + 1, by omega, by rw [Function.iterate_succ_apply', he], fun l hl => ?_⟩
          by_cases hli : l < i
          · exact hnz l hli
          · obtain rfl : l = i := by omega
            rw [he]; exact h0
      · obtain ⟨c, o⟩ := s
        obtain ⟨s', hb, hl⟩ := (Exec.loop_unfold h0).mp ht
        cases (hf _).det hb
        exact hl

/-! ## Orbits of loops that forget -/

section Orbit

variable (b : Prog) (α : Nat)

def ChainL : List Nat → Nat → Prop
  | [], _ => True
  | u :: h, v => u ≠ 0 ∧ Exec b (u, α) (v, α) ∧ ChainL h u

/-- `x` reaches `y` in at least one step, every node before `y` satisfying `P`. -/
inductive Path (P : Nat → Prop) : Nat → Nat → Prop
  | one {x y} : P x → Exec b (x, α) (y, α) → Path P x y
  | cons {x z y} : P x → Exec b (x, α) (z, α) → Path P z y → Path P x y

variable {b α}

theorem Path.head {P x y} (h : Path b α P x y) : P x := by cases h <;> assumption

theorem Path.snoc {P x y z} (h : Path b α P x y) (hy : P y) (he : Exec b (y, α) (z, α)) :
    Path b α P x z := by
  induction h with
  | one hx hxy => exact .cons hx hxy (.one hy he)
  | cons hx hxz _ ih => exact .cons hx hxz (ih hy he)

theorem chain_path {hist v} (hc : ChainL b α hist v) : ∀ u ∈ hist, Path b α (· ≠ 0) u v := by
  induction hist generalizing v with
  | nil => simp
  | cons w h ih =>
    obtain ⟨hw, he, hc⟩ := hc
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .one hw he
    · exact (ih hc u hu).snoc hw he

theorem scan_path {T K v hist x} (hc : ChainL b α hist x) (hs : scanB T K v hist = true) :
    ∃ u, Path b α (fun y => y ≠ 0 ∧ T ≤ y) u x ∧ u < v ∧ (v - u) % K = 0 := by
  induction hist generalizing x with
  | nil => simp [scanB] at hs
  | cons w h ih =>
    obtain ⟨hw, he, hc⟩ := hc
    simp only [scanB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hs
    obtain ⟨hT, hs | hs⟩ := hs
    · exact ⟨w, .one ⟨hw, hT⟩ he, hs⟩
    · obtain ⟨u, hp, huv⟩ := ih hc hs
      exact ⟨u, hp.snoc ⟨hw, hT⟩ he, huv⟩

end Orbit

end Counters
