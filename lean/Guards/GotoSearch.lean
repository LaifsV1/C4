import Guards.Flat
import Guards.Goto

/-! Search for a halt or a repeatable segment. The proof of a finite
search is erased. The evaluator just checks successive prefixes. -/
namespace Jump
open Rings

def le (s t : State) := s.1 == t.1 && leCells s.2 t.2

private theorem transCells {x y z : Cells} (h : leCells x y) (g : leCells y z) :
    leCells x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [leCells]
  | cons a l ih =>
    cases y <;> cases z <;> simp [leCells] at *
    exact ⟨by omega, ih h.2 g.2⟩

theorem leTrans {x y z} (h : le x y) (g : le y z) : le x z := by
  simp [le] at *
  exact ⟨h.1.trans g.1,transCells h.2 g.2⟩

theorem leRefl (s) : le s s := by
  obtain ⟨i,xs⟩ := s
  simp [le]; induction xs <;> simp_all [leCells]

theorem comparable (m : Mode) (p : Code) (xs : Cells) (N : Nat) :
    ∃ i j, N ≤ i ∧ i < j ∧ le (run (step m p) (0,xs) i) (run (step m p) (0,xs) j) := by
  let r := run (step m p) (0,xs)
  obtain ⟨i,j,hij,h⟩ := dickson (xs.length+2)
    (fun n => (r (N+n)).1 :: (p.length - (r (N+n)).1) :: (r (N+n)).2)
    (by intro n; simp [r,(runBounds m p xs _).2])
  have hi : (r (N+i)).1 ≤ p.length := (runBounds ..).1
  have hj : (r (N+j)).1 ≤ p.length := (runBounds ..).1
  refine ⟨N+i,N+j,by omega,by omega,?_⟩
  change le (r _) (r _)
  simp [le,leCells] at h ⊢
  exact ⟨by omega,h.2.2⟩

-- A bad starting point must have bounded data, so either some state
-- repeats or all sufficiently late positions are good.
theorem eventuallyGood (r : Nat → State) (good : State → Bool) (bound : Nat)
    (tag : State → Nat) (small : ∀ i, 1 ≤ i → good (r i) = false → tag (r i) ≤ bound)
    (inj : ∀ i j, 1 ≤ i → 1 ≤ j → good (r i) = false → good (r j) = false →
      tag (r i) = tag (r j) → r i = r j)
    (nr : ∀ i j, i < j → r i ≠ r j) :
    ∃ N, ∀ i, N ≤ i → good (r i) = true := by
  suffices ∀ b : Nat, ∃ N, 1 ≤ N ∧ ∀ i, N ≤ i → good (r i) = false → b < tag (r i) + 1 by
    obtain ⟨N,hN,h⟩ := this (bound+1)
    refine ⟨N,fun i hi => ?_⟩
    cases e : good (r i) with
    | true => rfl
    | false => have := h i hi e; have := small i (by omega) e; omega
  intro b
  induction b with
  | zero => exact ⟨1,by omega,by intros; omega⟩
  | succ b ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases ex : ∃ i, N ≤ i ∧ good (r i) = false ∧ tag (r i) = b
    · obtain ⟨i,hi,hg,ht⟩ := ex
      refine ⟨i+1,by omega,fun j hj he => ?_⟩
      have := h j (by omega) he
      have hn : tag (r i) ≠ tag (r j) := fun eq =>
        nr i j (by omega) (inj i j (by omega) (by omega) hg he eq)
      omega
    · refine ⟨N,hN,fun i hi he => ?_⟩
      have := h i hi he
      have hn : tag (r i) ≠ b := fun eq => ex ⟨i,hi,he,eq⟩
      omega

variable {f : Next} {s : State} {good : State → Bool}

def certificate (f : Next) (s : State) (good : State → Bool) (j : Nat) :=
  let r := run f s
  (f (r j)).isNone || (List.range j).any fun i =>
    r i == r j || (le (r i) (r j) && (List.range j).all fun k => k < i || good (r k))

def Complete (f : Next) (s : State) (good : State → Bool) :=
  ∃ j, certificate f s good j = true

theorem complete {m p xs}
    (h : ∀ r, r = run (step m p) (0,xs) → (∀ i j, i < j → r i ≠ r j) →
      ∃ N, ∀ i, N ≤ i → good (r i) = true) : Complete (step m p) (0,xs) good := by
  let r := run (step m p) (0,xs)
  by_cases nr : ∀ i j, i < j → r i ≠ r j
  · obtain ⟨N,hN⟩ := h r rfl nr
    obtain ⟨i,j,hi,hij,hij'⟩ := comparable m p xs N
    refine ⟨j,?_⟩
    simp only [certificate,Bool.or_eq_true,List.any_eq_true,List.mem_range,
      Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact .inr ⟨i,hij,.inr ⟨hij',fun k _ => by by_cases hk : k < i; exact .inl hk; exact .inr (hN k (by omega))⟩⟩
  · simp only [Classical.not_forall] at nr
    obtain ⟨i,j,hij,he⟩ := nr
    refine ⟨j,?_⟩
    simp only [certificate,Bool.or_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq]
    exact .inr ⟨i,hij,.inl (Classical.byContradiction he)⟩

def Sim (f : Next) (s : State) (good : State → Bool) : Prop :=
  ∀ i j, i < j → good (run f s i) → le (run f s i) (run f s j) → f (run f s i) ≠ none →
    f (run f s j) ≠ none ∧ le (run f s (i+1)) (run f s (j+1))

private theorem pump (sim : Sim f s good) (i j : Nat) (lt : i < j)
    (alive : ∀ k, k < j → f (run f s k) ≠ none)
    (h : run f s i = run f s j ∨
      (le (run f s i) (run f s j) ∧ ∀ k, i ≤ k → k < j → good (run f s k))) :
    ¬ Stops f s := by
  let r := run f s
  let R (k n : Nat) := if r i = r j then r k = r n else le (r k) (r n) = true
  have base : R i j := by
    unfold R; split
    · assumption
    · exact (h.resolve_left (by assumption)).1
  have tr (n) (hn : R j n) : R i n := by
    by_cases e : r i = r j
    · simp only [R,e,ite_true] at hn ⊢; exact hn
    · simp only [R,e,ite_false] at base hn ⊢; exact leTrans base hn
  have loop (d) : ∃ k, i ≤ k ∧ k < j ∧ R k (j+d) ∧ f (r (j+d)) ≠ none := by
    have progress (k n) (lo : i ≤ k) (hi : k < j) (hn : j ≤ n) (rel : R k n) :
        f (r n) ≠ none ∧ R (k+1) (n+1) := by
      by_cases eq : r i = r j <;> simp only [R,eq,ite_true,ite_false] at rel ⊢
      · exact ⟨by rw [← rel]; exact alive k hi,congrArg (advance f) rel⟩
      · exact sim k n (by omega) ((h.resolve_left (by assumption)).2 k lo hi) rel (alive k hi)
    induction d with
    | zero => exact ⟨i,by omega,lt,base,(progress i j (by omega) lt (by omega) base).1⟩
    | succ d ih =>
      obtain ⟨k,lo,hi,hk,_⟩ := ih
      have hh := (progress k (j+d) lo hi (by omega) hk).2
      by_cases e : k+1 = j
      · rw [e] at hh
        exact ⟨i,by omega,lt,tr _ hh,(progress i _ (by omega) lt (by omega) (tr _ hh)).1⟩
      · exact ⟨k+1,by omega,by omega,hh,(progress (k+1) _ (by omega) (by omega) (by omega) hh).1⟩
  rintro ⟨n,hn⟩
  by_cases hn' : n < j
  · exact alive n hn' hn
  obtain ⟨_,_,_,_,hne⟩ := loop (n-j)
  rw [Nat.add_sub_cancel' (by omega)] at hne
  exact hne hn

def decideRun (h : Complete f s good) : Bool :=
  (f (run f s (search (certificate f s good) h 0 (Nat.zero_le _)).val)).isNone

theorem decideRun_spec (h : Complete f s good) (sim : Sim f s good) :
    decideRun h = true ↔ Stops f s := by
  let e := search (certificate f s good) h 0 (Nat.zero_le _)
  have hc := e.property.2.1
  change (f (run f s e.val)).isNone = true ↔ _
  rw [Option.isNone_iff_eq_none]
  constructor
  · exact fun he => ⟨_,he⟩
  intro hh
  apply Classical.byContradiction
  intro hne
  simp only [certificate,Bool.or_eq_true,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,Option.isNone_iff_eq_none] at hc
  obtain ⟨i,hi,rel⟩ := hc.resolve_left hne
  refine pump sim i e.val hi ?_ ?_ hh
  · intro k hk he
    have := e.property.2.2 k (Nat.zero_le _) hk
    simp [certificate,he] at this
  · rcases rel with h' | ⟨le',all⟩
    · exact .inl h'
    · exact .inr ⟨le',fun k lo hi => (all k hi).resolve_left (by omega)⟩

end Jump
