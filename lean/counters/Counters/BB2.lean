import Counters.Main

/-!
# The busy beaver function for two counters is computable

`bb2 n` runs `decide2` on every program of size `n`, and for those that halt takes the
number of steps to halt. Because `decide2` is correct, `bb2 n` is the two-counter busy
beaver: every balanced program of size `n` that halts has halted after `bb2 n` steps
(`bb2_upper`), and some balanced program of size `n` takes exactly `bb2 n` steps
(`bb2_attained`). Programs start with both counters at 0.
-/

namespace Counters
open Cmd

instance (c : Config) : Decidable (halted c) := inferInstanceAs (Decidable (c.new = []))

/-! ## Parsing is sound -/

theorem parseAux_sound : ∀ (n : Nat) (l : List Cmd) (t : Prog) (r : List Cmd),
    parseAux n l = some (t, r) → t.flat ++ r = l
  | 0, _, _, _, h => by simp [parseAux] at h
  | _ + 1, [], t, r, h => by simp [parseAux] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, I :: xs, t, r, h => by
    simp only [parseAux, Option.map_eq_some_iff] at h
    obtain ⟨⟨t', r'⟩, h1, h2⟩ := h; cases h2
    simp [Prog.flat, parseAux_sound n xs t' r' h1]
  | n + 1, D :: xs, t, r, h => by
    simp only [parseAux, Option.map_eq_some_iff] at h
    obtain ⟨⟨t', r'⟩, h1, h2⟩ := h; cases h2
    simp [Prog.flat, parseAux_sound n xs t' r' h1]
  | n + 1, N :: xs, t, r, h => by
    simp only [parseAux, Option.map_eq_some_iff] at h
    obtain ⟨⟨t', r'⟩, h1, h2⟩ := h; cases h2
    simp [Prog.flat, parseAux_sound n xs t' r' h1]
  | _ + 1, J :: xs, t, r, h => by
    simp [parseAux] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, T :: xs, t, r, h => by
    simp only [parseAux] at h
    split at h
    · rename_i b r1 h1
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨q, r'⟩, h2, h3⟩ := h; cases h3
      have e1 := parseAux_sound n xs b (J :: r1) h1
      have e2 := parseAux_sound n r1 q r' h2
      simp [Prog.flat, ← e1, ← e2]
    · simp at h

theorem parse_sound {l : List Cmd} {t : Prog} (h : parse l = some t) : t.flat = l := by
  unfold parse at h
  split at h
  · rename_i t' h'
    cases h
    simpa using parseAux_sound _ _ _ _ h'
  · simp at h

/-! ## Halted machines stay halted -/

theorem iter_halted {c : Config} (h : halted c) : ∀ k, iter k c = c
  | 0 => rfl
  | k + 1 => by
    have : step c = c := by
      obtain ⟨r1, r2, new, old⟩ := c
      simp only [halted] at h; subst h; rfl
    simp only [iter, this]; exact iter_halted h k

theorem halted_mono {c : Config} {j k : Nat} (h : halted (iter j c)) (hjk : j ≤ k) :
    halted (iter k c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rwa [iter_add, iter_halted h]

/-! ## The function -/

/-- All command lists of length `n`. -/
def words : Nat → List (List Cmd)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [I, D, N, T, J].map (· :: w)

theorem mem_words {n : Nat} {w : List Cmd} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x w => cases x <;> simp [words, ih]

/-- The start configuration: both counters 0. -/
def start (p : List Cmd) : Config := ⟨0, 0, p, []⟩

/-- Steps to halt, for a balanced program that halts; `none` otherwise. -/
def stepsOf (p : List Cmd) : Option Nat :=
  match h : parse p with
  | some t =>
    if hd : decTree t (0, 0) = true then
      have hh : ∃ k, halted (iter k (start p)) := by
        have := (decide2_spec p ⟨t, parse_sound h⟩ 0 0).1 (by simp [decide2, h, hd])
        exact this
      some (Nat.find hh)
    else none
  | none => none

/-- The two-counter busy beaver function. -/
def bb2 (n : Nat) : Nat := ((words n).filterMap stepsOf).foldr max 0

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem foldr_max_mem {l : List Nat} (h : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl; simp
    · simp only [List.foldr_cons, List.mem_cons]
      rcases Nat.le_total a (l.foldr max 0) with h' | h'
      · exact Or.inr (by rw [Nat.max_eq_right h']; exact ih hl)
      · exact Or.inl (Nat.max_eq_left h')

theorem stepsOf_some {p : List Cmd} {m : Nat} (h : stepsOf p = some m) :
    Balanced p ∧ halted (iter m (start p)) ∧ ∀ k < m, ¬ halted (iter k (start p)) := by
  unfold stepsOf at h
  split at h
  · rename_i t ht
    split at h
    · cases h
      exact ⟨⟨t, parse_sound ht⟩, Nat.find_spec (p := fun k => halted (iter k (start p))) _,
        fun k hk => Nat.find_min (p := fun k => halted (iter k (start p))) _ hk⟩
    · simp at h
  · simp at h

theorem stepsOf_halts {p : List Cmd} (hp : Balanced p) (hh : ∃ k, halted (iter k (start p))) :
    ∃ m, stepsOf p = some m := by
  obtain ⟨t, rfl⟩ := hp
  have hd : decTree t (0, 0) = true := by
    have := (decide2_spec t.flat ⟨t, rfl⟩ 0 0).2 hh
    simpa [decide2, parse_flat] using this
  unfold stepsOf
  split
  · rename_i t' ht'
    rw [parse_flat] at ht'; cases ht'
    simp only [hd, ↓reduceDIte]; exact ⟨_, rfl⟩
  · rename_i ht'; rw [parse_flat] at ht'; cases ht'

/-! ## It is the busy beaver function -/

/-- Every balanced program of size `n` that halts has halted after `bb2 n` steps. -/
theorem bb2_upper {n : Nat} {p : List Cmd} (hp : Balanced p) (hn : p.length = n)
    (hh : ∃ k, halted (iter k (start p))) : halted (iter (bb2 n) (start p)) := by
  obtain ⟨m, hm⟩ := stepsOf_halts hp hh
  have hle : m ≤ bb2 n :=
    le_foldr_max (List.mem_filterMap.2 ⟨p, mem_words.2 hn, hm⟩)
  exact halted_mono (stepsOf_some hm).2.1 hle

/-- Some balanced program of size `n` halts after exactly `bb2 n` steps. -/
theorem bb2_attained (n : Nat) : ∃ p, Balanced p ∧ p.length = n ∧
    halted (iter (bb2 n) (start p)) ∧ ∀ k < bb2 n, ¬ halted (iter k (start p)) := by
  have hne : (words n).filterMap stepsOf ≠ [] := by
    -- `+` repeated `n` times is balanced and halts
    let incs : Nat → Prog := fun k => k.repeat .inc .nil
    have hf : ∀ k, (incs k).flat = List.replicate k I := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp only [incs, Nat.repeat] at ih ⊢; simp [Prog.flat, ih, List.replicate_succ]
    have hrun : ∀ k a b old, halted (iter k ⟨a, b, List.replicate k I, old⟩) := by
      intro k; induction k with
      | zero => intro a b old; rfl
      | succ k ih => intro a b old; exact ih (a + 1) b (I :: old)
    obtain ⟨m, hm⟩ := stepsOf_halts ⟨incs n, hf n⟩ ⟨n, hrun n 0 0 []⟩
    exact List.ne_nil_of_mem (List.mem_filterMap.2 ⟨_, mem_words.2 (List.length_replicate ..), hm⟩)
  obtain ⟨p, hw, hs⟩ := List.mem_filterMap.1 (foldr_max_mem hne)
  exact ⟨p, (stepsOf_some hs).1, mem_words.1 hw, (stepsOf_some hs).2⟩

end Counters
