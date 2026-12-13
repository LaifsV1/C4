import C4.BusyBeaver
import C4.Finder
import C4.Prefix
import C4.Cycler
import C4.Suffix

/-! The per-program check with all three methods: run to halt, abstract interpretation, bouncers. -/

namespace C4

/-- Try cheap things first: a short run, then the two non-halting proofs, and only then the full
run to `B + 1` steps (which most non-halting programs would otherwise pay for). -/
def checkProg2 (B Kmax fuel : Nat) (p : List Cmd) : Bool :=
  match firstHalt (min 200 (B + 1)) (init p) with
  | some k => decide (k ≤ B)
  | none =>
    neverHalts p Kmax fuel || bouncer p ||
    match firstHalt (B + 1) (init p) with
    | some k => decide (k ≤ B)
    | none => false

theorem checkProg2_sound {B Kmax fuel : Nat} {p : List Cmd} (h : checkProg2 B Kmax fuel p = true) :
    ∀ k, HaltsAt p k → k ≤ B := by
  intro k hk
  unfold checkProg2 at h
  split at h
  · rename_i k0 h0
    have := HaltsAt.unique hk (firstHalt_spec h0)
    simp at h; omega
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact absurd hk.1 (neverHalts_sound h k)
    · exact absurd hk.1 (bouncer_sound h k)
    · split at h
      · rename_i k0 h0
        have := HaltsAt.unique hk (firstHalt_spec h0)
        simp at h; omega
      · simp at h

theorem bbUpper_of_check2 {n B Kmax fuel : Nat}
    (h : allProgs (checkProg2 B Kmax fuel) n 0 [] = true) : BBUpper n B := by
  intro p hl hc hb k hk
  have := allProgs_sound _ n 0 [] h p hl hc hb
  simpa using checkProg2_sound this k hk

end C4

namespace C4
open Cmd

/-- A prefix proved never to halt on its own (so neither does any program it starts). -/
def prefixNH (Kmax fuel : Nat) (q : List Cmd) : Bool :=
  (firstHalt 200 (init q)).isNone && neverHalts q Kmax fuel

theorem prefixNH_sound {Kmax fuel : Nat} {q : List Cmd} (h : prefixNH Kmax fuel q = true) :
    ∀ k, ¬ halted (iter k (init q)) := by
  simp only [prefixNH, Bool.and_eq_true] at h
  exact neverHalts_sound h.2

/-- Like `allProgs`, but a subtree whose prefix (ending in `]`) passes `pre` is accepted whole. -/
def allProgsP (f pre : List Cmd → Bool) : Nat → Nat → List Cmd → Bool
  | 0, d, acc => if d = 0 then f acc.reverse else true
  | n + 1, d, acc =>
    if n + 1 < d then true
    else if acc.head? == some J && pre acc.reverse then true
    else allProgsP f pre n d (I :: acc) && allProgsP f pre n d (D :: acc) &&
      allProgsP f pre n d (N :: acc) && allProgsP f pre n (d + 1) (T :: acc) &&
      (if d = 0 then true else allProgsP f pre n (d - 1) (J :: acc))

theorem allProgsP_sound (f pre : List Cmd → Bool) : ∀ (n d : Nat) (acc : List Cmd),
    allProgsP f pre n d acc = true → ∀ p : List Cmd, p.length = n → (∀ x ∈ p, x ∈ Cmd5) →
      balB d p = true →
        f (acc.reverse ++ p) = true ∨ ∃ q s, acc.reverse ++ p = q ++ s ∧ pre q = true
  | 0, d, acc, h, p, hl, _, hb => by
    match p, hl with
    | [], _ =>
      simp [balB] at hb; subst hb
      simp [allProgsP] at h; left; simpa using h
  | n + 1, d, acc, h, p, hl, hc, hb => by
    match p, hl with
    | x :: p, hl =>
      have hl' : p.length = n := by simpa using hl
      have hc' : ∀ y ∈ p, y ∈ Cmd5 := fun y hy => hc y (List.mem_cons_of_mem _ hy)
      have hle := balB_le d (x :: p) hb
      have hnd : ¬ (n + 1 < d) := by simp at hle; omega
      simp only [allProgsP, hnd, ite_false] at h
      split at h
      · rename_i hpre
        right
        simp only [Bool.and_eq_true] at hpre
        exact ⟨acc.reverse, x :: p, rfl, hpre.2⟩
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hI, hD⟩, hN⟩, hT⟩, hJ⟩ := h
        have hx : x ∈ Cmd5 := hc x (List.mem_cons_self ..)
        have e : ∀ y, (acc.reverse ++ y :: p) = (y :: acc).reverse ++ p := by intro y; simp
        simp only [Cmd5, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · rw [e]; exact allProgsP_sound f pre n d _ hI p hl' hc' hb
        · rw [e]; exact allProgsP_sound f pre n d _ hD p hl' hc' hb
        · rw [e]; exact allProgsP_sound f pre n d _ hN p hl' hc' hb
        · rw [e]; exact allProgsP_sound f pre n (d + 1) _ hT p hl' hc' hb
        · simp only [balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
          simp only [hb.1, ite_false] at hJ
          rw [e]; exact allProgsP_sound f pre n (d - 1) _ hJ p hl' hc' hb.2

theorem bbUpper_of_checkP {n B Kmax fuel : Nat}
    (h : allProgsP (checkProg2 B Kmax fuel) (prefixNH Kmax fuel) n 0 [] = true) : BBUpper n B := by
  intro p hl hc hb k hk
  rcases allProgsP_sound _ _ n 0 [] h p hl hc hb with h1 | ⟨q, s, hqs, hq⟩
  · simpa using checkProg2_sound h1 k hk
  · simp at hqs
    rw [hqs] at hk
    exact absurd hk.1 (prefix_nonhalt (prefixNH_sound hq) s k)

end C4

namespace C4
open Cmd

/-- The fast per-program check: short run, shifted cycle, abstract interpretation, bouncer
certificate, and only then the full run. -/
def checkProg3 (B Kmax fuel : Nat) (p : List Cmd) : Bool :=
  match firstHalt (min 200 (B + 1)) (init p) with
  | some k => decide (k ≤ B)
  | none =>
    cycle p 2000 || neverHalts p Kmax fuel || bouncer p ||
    match firstHalt (B + 1) (init p) with
    | some k => decide (k ≤ B)
    | none => false

theorem checkProg3_sound {B Kmax fuel : Nat} {p : List Cmd} (h : checkProg3 B Kmax fuel p = true) :
    ∀ k, HaltsAt p k → k ≤ B := by
  intro k hk
  unfold checkProg3 at h
  split at h
  · rename_i k0 h0
    have := HaltsAt.unique hk (firstHalt_spec h0)
    simp at h; omega
  · simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact absurd hk.1 (cycle_sound h k)
    · exact absurd hk.1 (neverHalts_sound h k)
    · exact absurd hk.1 (bouncer_sound h k)
    · split at h
      · rename_i k0 h0
        have := HaltsAt.unique hk (firstHalt_spec h0)
        simp at h; omega
      · simp at h

def prefixNH3 (Kmax fuel : Nat) (q : List Cmd) : Bool :=
  (firstHalt 200 (init q)).isNone && (cycle q 2000 || neverHalts q Kmax fuel)

theorem prefixNH3_sound {Kmax fuel : Nat} {q : List Cmd} (h : prefixNH3 Kmax fuel q = true) :
    ∀ k, ¬ halted (iter k (init q)) := by
  simp only [prefixNH3, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · exact cycle_sound h
  · exact neverHalts_sound h

theorem bbUpper_of_check3 {n B Kmax fuel : Nat}
    (h : allProgsP (checkProg3 B Kmax fuel) (prefixNH3 Kmax fuel) n 0 [] = true) : BBUpper n B := by
  intro p hl hc hb k hk
  rcases allProgsP_sound _ _ n 0 [] h p hl hc hb with h1 | ⟨q, s, hqs, hq⟩
  · simpa using checkProg3_sound h1 k hk
  · simp at hqs
    rw [hqs] at hk
    exact absurd hk.1 (prefix_nonhalt (prefixNH3_sound hq) s k)

end C4

namespace C4
open Cmd

/-- Like `allProgsP`, but the last command is always `]`: programs ending in `+ - >` are covered
by `suffix_bound` and the value for `n - 1`. -/
def allProgsS (f pre : List Cmd → Bool) : Nat → Nat → List Cmd → Bool
  | 0, d, acc => if d = 0 then f acc.reverse else true
  | n + 1, d, acc =>
    if n + 1 < d then true
    else if acc.head? == some J && pre acc.reverse then true
    else if n = 0 then (if d = 1 then allProgsS f pre 0 0 (J :: acc) else true)
    else allProgsS f pre n d (I :: acc) && allProgsS f pre n d (D :: acc) &&
      allProgsS f pre n d (N :: acc) && allProgsS f pre n (d + 1) (T :: acc) &&
      (if d = 0 then true else allProgsS f pre n (d - 1) (J :: acc))

def Plain (c : Cmd) : Prop := c = I ∨ c = D ∨ c = N

theorem allProgsS_sound (f pre : List Cmd → Bool) : ∀ (n d : Nat) (acc : List Cmd),
    allProgsS f pre n d acc = true → ∀ p : List Cmd, p.length = n → (∀ x ∈ p, x ∈ Cmd5) →
      balB d p = true →
        f (acc.reverse ++ p) = true ∨ (∃ q s, acc.reverse ++ p = q ++ s ∧ pre q = true) ∨
        (∃ q c, acc.reverse ++ p = q ++ [c] ∧ Plain c)
  | 0, d, acc, h, p, hl, _, hb => by
    match p, hl with
    | [], _ =>
      simp [balB] at hb; subst hb
      simp [allProgsS] at h; left; simpa using h
  | n + 1, d, acc, h, p, hl, hc, hb => by
    match p, hl with
    | x :: p, hl =>
      have hl' : p.length = n := by simpa using hl
      have hc' : ∀ y ∈ p, y ∈ Cmd5 := fun y hy => hc y (List.mem_cons_of_mem _ hy)
      have hle := balB_le d (x :: p) hb
      have hnd : ¬ (n + 1 < d) := by simp at hle; omega
      have hx : x ∈ Cmd5 := hc x (List.mem_cons_self ..)
      have e : ∀ y, (acc.reverse ++ y :: p) = (y :: acc).reverse ++ p := by intro y; simp
      simp only [allProgsS, hnd, ite_false] at h
      split at h
      · rename_i hpre
        right; left
        simp only [Bool.and_eq_true] at hpre
        exact ⟨acc.reverse, x :: p, rfl, hpre.2⟩
      · split at h
        · -- last position
          rename_i hn0
          subst hn0
          have hp : p = [] := List.eq_nil_of_length_eq_zero hl'
          subst hp
          simp only [Cmd5, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · right; right; exact ⟨acc.reverse, I, by simp, Or.inl rfl⟩
          · right; right; exact ⟨acc.reverse, D, by simp, Or.inr (Or.inl rfl)⟩
          · right; right; exact ⟨acc.reverse, N, by simp, Or.inr (Or.inr rfl)⟩
          · simp [balB] at hb
          · simp only [balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
            have hd : d = 1 := by simp [balB] at hb; omega
            subst hd
            simp only [ite_true] at h
            left; rw [e]; simpa using h
        · rename_i hn0
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨hI, hD⟩, hN⟩, hT⟩, hJ⟩ := h
          simp only [Cmd5, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · rw [e]; exact allProgsS_sound f pre n d _ hI p hl' hc' hb
          · rw [e]; exact allProgsS_sound f pre n d _ hD p hl' hc' hb
          · rw [e]; exact allProgsS_sound f pre n d _ hN p hl' hc' hb
          · rw [e]; exact allProgsS_sound f pre n (d + 1) _ hT p hl' hc' hb
          · simp only [balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
            simp only [hb.1, ite_false] at hJ
            rw [e]; exact allProgsS_sound f pre n (d - 1) _ hJ p hl' hc' hb.2

theorem balB_snoc {c : Cmd} (hc : Plain c) : ∀ (d : Nat) (q : List Cmd),
    balB d (q ++ [c]) = balB d q
  | d, [] => by rcases hc with rfl | rfl | rfl <;> rfl
  | d, x :: q => by
    cases x <;> simp only [List.cons_append, balB] <;> rw [balB_snoc hc]

theorem bbUpper_of_checkS {n B B' Kmax fuel : Nat} (hprev : BBUpper n B') (hB : B' + 1 ≤ B)
    (h : allProgsS (checkProg3 B Kmax fuel) (prefixNH3 Kmax fuel) (n + 1) 0 [] = true) :
    BBUpper (n + 1) B := by
  intro p hl hc hb k hk
  rcases allProgsS_sound _ _ (n + 1) 0 [] h p hl hc hb with h1 | ⟨q, s, hqs, hq⟩ | ⟨q, c, hqc, hpc⟩
  · simpa using checkProg3_sound h1 k hk
  · simp at hqs
    rw [hqs] at hk
    exact absurd hk.1 (prefix_nonhalt (prefixNH3_sound hq) s k)
  · simp at hqc
    subst hqc
    have hT : c ≠ T := by rcases hpc with rfl | rfl | rfl <;> decide
    have hJ : c ≠ J := by rcases hpc with rfl | rfl | rfl <;> decide
    obtain ⟨kq, hkq, hle⟩ := suffix_bound hT hJ hk
    have hql : q.length = n := by simpa using hl
    have hqc : ∀ x ∈ q, x ∈ Cmd5 := fun x hx => hc x (List.mem_append_left _ hx)
    have hqb : Balanced q := by unfold Balanced at hb ⊢; rwa [balB_snoc hpc] at hb
    have := hprev q hql hqc hqb kq hkq
    omega

end C4

namespace C4
open Cmd

/-- A node passes if all its children do (whatever the prefix test says). Used to combine
chunks without evaluating the prefix test in the kernel. -/
theorem allProgsS_of_children {f pre : List Cmd → Bool} {n d : Nat} {acc : List Cmd} (hn : n ≠ 0)
    (h : (allProgsS f pre n d (I :: acc) && allProgsS f pre n d (D :: acc) &&
      allProgsS f pre n d (N :: acc) && allProgsS f pre n (d + 1) (T :: acc) &&
      (if d = 0 then true else allProgsS f pre n (d - 1) (J :: acc))) = true) :
    allProgsS f pre (n + 1) d acc = true := by
  unfold allProgsS
  split
  · rfl
  · split
    · rfl
    · exact h

end C4
