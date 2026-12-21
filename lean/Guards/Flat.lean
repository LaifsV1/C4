import Guards.Depth

/-! Termination of flat ordinary programs on any finite nonempty ring. -/
namespace Rings
open Mixed P

-- Keep an infinite subsequence of suffix minima.
private theorem suffixMin (f : Nat → Nat) (i : Nat) :
    ∃ j, i ≤ j ∧ ∀ k, j ≤ k → f j ≤ f k := by
  suffices ∀ n j, f j = n → i ≤ j → ∃ l, i ≤ l ∧ ∀ k, l ≤ k → f l ≤ f k from
    this _ i rfl (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j hj hij
    by_cases h : ∃ k, j ≤ k ∧ f k < n
    · obtain ⟨k,hk,hkn⟩ := h
      exact ih _ hkn k rfl (by omega)
    · exact ⟨j,hij,fun k hk => Nat.le_of_not_gt (fun ht => h ⟨k,hk,by omega⟩)⟩

private theorem subseq (f : Nat → Nat) :
    ∃ g : Nat → Nat, ∀ i j, i < j → g i < g j ∧ f (g i) ≤ f (g j) := by
  obtain ⟨pick,h⟩ := Classical.axiomOfChoice (suffixMin f)
  let g : Nat → Nat := Nat.rec (pick 0) (fun _ x => pick (x+1))
  have hs : ∀ i, g i < g (i+1) := fun i => (h (g i+1)).1
  have hm : ∀ i j, i < j → g i < g j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      have := hs j
      by_cases e : i = j
      · subst i; exact this
      · have := ih (by omega); omega
  refine ⟨g,fun i j hij => ⟨hm i j hij,?_⟩⟩
  have he := Nat.le_of_lt (hm i j hij)
  cases i with
  | zero => exact (h 0).2 _ he
  | succ i => exact (h (g i+1)).2 _ he

def leCells : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x ≤ y) && leCells xs ys
  | _, _ => false

theorem dickson (k : Nat) (f : Nat → List Nat) (h : ∀ i, (f i).length = k) :
    ∃ i j, i < j ∧ leCells (f i) (f j) = true := by
  induction k generalizing f with
  | zero =>
    have e : ∀ i, f i = [] := fun i => List.eq_nil_of_length_eq_zero (h i)
    exact ⟨0,1,by decide,by simp [e,leCells]⟩
  | succ k ih =>
    obtain ⟨g,hg⟩ := subseq (fun i => (f i).headD 0)
    obtain ⟨i,j,hij,ht⟩ := ih (fun i => (f (g i)).tail) (by intro i; simp [h])
    obtain ⟨hlt,hle⟩ := hg i j hij
    refine ⟨g i,g j,hlt,?_⟩
    have hi := h (g i)
    have hj := h (g j)
    generalize f (g i) = u at hi hle ht ⊢
    generalize f (g j) = v at hj hle ht ⊢
    cases u <;> cases v <;> simp [leCells,List.headD] at hi hj ht hle ⊢
    exact ⟨hle,ht⟩

def straight : P → List Nat → List Nat
  | .inc, x::xs => (x+1)::xs
  | .dec, x::xs => (x-1)::xs
  | .swap, x::xs => xs ++ [x]
  | .seq a b, s => straight b (straight a s)
  | _, s => s

theorem sameLength (p : P) (s : List Nat) : (straight p s).length = s.length := by
  induction p generalizing s with
  | seq a b ia ib => simp [straight,ia,ib]
  | _ => cases s <;> simp [straight]

theorem straightRun (p : P) (h : depth p = 0) (s : List Nat) (hs : 0 < s.length) :
    Runs p s (straight p s) := by
  induction p generalizing s with
  | seq a b ia ib =>
    simp [depth] at h
    exact .both (ia h.1 s hs) (ib h.2 _ (by rw [sameLength]; exact hs))
  | _ => cases s <;> simp [depth] at h hs <;> simp [straight] <;> constructor

private theorem appendLe (s t : List Nat) (x y : Nat) (h : leCells s t = true) (hle : x ≤ y) :
    leCells (s ++ [x]) (t ++ [y]) = true := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [leCells]
  | cons a s ih =>
    cases t <;> simp [leCells] at *
    exact ⟨h.1,ih _ h.2⟩

theorem mono (p : P) (s t : List Nat) (h : leCells s t = true) :
    leCells (straight p s) (straight p t) = true := by
  induction p generalizing s t with
  | seq a b ia ib => exact ib _ _ (ia _ _ h)
  | swap =>
    cases s <;> cases t <;> simp [leCells,straight] at *
    exact appendLe _ _ _ _ h.2 h.1
  | _ => cases s <;> cases t <;> simp_all [straight,leCells] <;> omega


-- Search until the first event. The existence proof is erased at runtime.
private def search (b : Nat → Bool) (limit : ∃ n, b n = true)
    (i : Nat) (hi : i ≤ Classical.choose limit) :
    {j : Nat // i ≤ j ∧ b j = true ∧ ∀ l, i ≤ l → l < j → b l = false} :=
  if h : b i = true then ⟨i,by simp [h]; intros; omega⟩
  else
    have next : i+1 ≤ Classical.choose limit := by
      have ne : i ≠ Classical.choose limit := fun e => h (e ▸ Classical.choose_spec limit)
      omega
    let j := search b limit (i+1) next
    ⟨j.val, Nat.le_trans (Nat.le_succ _) j.property.1, j.property.2.1, by
      intro l hl hlt
      by_cases e : l = i
      · simp_all
      exact j.property.2.2 l (by omega) hlt⟩
termination_by Classical.choose limit - i

def orbit (p : P) (s : List Nat) : Nat → List Nat
  | 0 => s
  | n+1 => straight p (orbit p s n)

theorem orbitLen (p : P) (s : List Nat) (i : Nat) : (orbit p s i).length = s.length := by
  induction i <;> simp_all [orbit,sameLength]

def event (p : P) (s : List Nat) (j : Nat) :=
  (orbit p s j).headD 0 == 0 || (List.range j).any (fun i => leCells (orbit p s i) (orbit p s j))

def firstEvent (p : P) (s : List Nat) := search (event p s) (by
  obtain ⟨i,j,hij,hle⟩ := dickson _ (orbit p s) (orbitLen p s)
  exact ⟨j,by simp only [event,Bool.or_eq_true,List.any_eq_true]
              exact .inr ⟨i,List.mem_range.mpr hij,hle⟩⟩) 0 (Nat.zero_le _)

variable {p : P} {s t : List Nat}

theorem orbitMono {i j : Nat} (h : leCells (orbit p s i) (orbit p s j) = true) (d : Nat) :
    leCells (orbit p s (i+d)) (orbit p s (j+d)) = true := by
  induction d with
  | zero => exact h
  | succ d ih => exact mono p _ _ ih

theorem hit (run : Runs p s t) : ∀ a u i, p = loop a → s = orbit a u i → depth a = 0 →
    ∃ j, i ≤ j ∧ (orbit a u j).headD 0 = 0 ∧
      (∀ k, i ≤ k → k < j → (orbit a u k).headD 0 ≠ 0) ∧ t = orbit a u j := by
  induction run with
  | stop =>
    intro a u i _ e _
    exact ⟨i,by simp [← e]; intros; omega⟩
  | more b tail _ ih =>
    intro a u i he e ha
    injection he with hp
    rename_i op _ _ _ _ _
    subst op
    have eq := unique b (straightRun a ha _ (by simp))
    rw [e] at eq
    obtain ⟨j,hj,hz,hk,ht⟩ := ih a u (i+1) rfl eq ha
    refine ⟨j,by omega,hz,?_,ht⟩
    intro k h1 h2
    by_cases h : k = i
    · simp [h,← e]
    exact hk k (by omega) h2
  | _ => intros; contradiction


def solve (p : P) (s : List Nat) : Option (List Nat) :=
  let v := orbit p s (firstEvent p s).val
  if v.headD 0 = 0 then some v else none

private theorem toHit (hp : depth p = 0) (hs : 0 < s.length) (n i : Nat)
    (last : (orbit p s (i+n)).headD 0 = 0)
    (prev : ∀ l, i ≤ l → l < i+n → (orbit p s l).headD 0 ≠ 0) :
    Runs (loop p) (orbit p s i) (orbit p s (i+n)) := by
  have len := orbitLen p s i
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at *
    generalize orbit p s i = v at len last ⊢
    cases v with
    | nil => simp at len; omega
    | cons x xs => change x = 0 at last; subst x; exact .stop
  | succ n ih =>
    have hn := prev i (by omega) (by omega)
    have b := straightRun p hp (orbit p s i) (by omega)
    have e : i+(n+1) = i+1+n := by omega
    rw [e] at last prev ⊢
    have tail := ih (i+1) last (fun l hl => prev l (by omega)) (orbitLen ..)
    generalize h : orbit p s i = v at hn b ⊢
    rw [orbit,h] at tail
    cases v with
    | nil => simp at hn
    | cons x xs =>
      cases x
      · simp at hn
      · exact .more b tail

theorem solveSpec (hp : depth p = 0) (hs : 0 < s.length) :
    solve p s = some t ↔ Runs (loop p) s t := by
  generalize he : firstEvent p s = e
  have ev := e.property.2.1
  have prev := e.property.2.2
  unfold solve
  rw [he]
  simp only [event,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at ev
  constructor
  · intro h
    have before : ∀ l, l < e.val → (orbit p s l).headD 0 ≠ 0 := by
      intro l hl hz
      have := prev l (Nat.zero_le _) hl
      simp only [event,hz,beq_self_eq_true,Bool.true_or] at this; contradiction
    dsimp only at h
    split at h
    · rename_i hz
      cases h
      simpa [orbit] using toHit hp hs e.val 0 (by simpa using hz) (by simpa using before)
    · contradiction
  · intro run
    obtain ⟨j,_,last,prior,ht⟩ := hit run p s 0 rfl rfl hp
    have ej : e.val ≤ j := by
      apply Nat.le_of_not_gt
      intro hj
      have := prev j (Nat.zero_le _) hj
      simp only [event,last,beq_self_eq_true,Bool.true_or] at this; contradiction
    have je : j ≤ e.val := by
      apply Nat.le_of_not_gt
      intro hj
      rcases ev with hz | ⟨i,hi,hle⟩
      · exact prior _ (Nat.zero_le _) hj hz
      have h := orbitMono hle (j-e.val)
      rw [show e.val+(j-e.val)=j by omega] at h
      apply prior (i+(j-e.val)) (by omega) (by omega)
      generalize orbit p s j = v at h last
      generalize orbit p s (i+(j-e.val)) = w at h ⊢
      cases v <;> cases w <;> simp [leCells,List.headD] at h last ⊢ <;> omega
    rw [Nat.le_antisymm ej je]
    rw [ite_eq_left last,ht]


theorem lengthEq (h : Runs p s t) : t.length = s.length := by
  induction h <;> simp_all

private def flat : P → List Nat → Option (List Nat)
  | .seq a b, s => (flat a s).bind (flat b)
  | .loop b, s => solve b s
  | p, s => some (straight p s)

private theorem flatSpec (ho : ordinary p = true) (hd : depth p ≤ 1) (hs : 0 < s.length) :
    flat p s = some t ↔ Runs p s t := by
  induction p generalizing s t with
  | seq a b ia ib =>
    simp [ordinary] at ho
    simp [depth,Nat.max_le] at hd
    rw [flat,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v,h,g⟩
      have ha := (ia ho.1 hd.1 hs).mp h
      exact .both ha ((ib ho.2 hd.2 (by rw [lengthEq ha]; exact hs)).mp g)
    · intro h
      cases h with
      | both ha hb =>
        exact ⟨_,(ia ho.1 hd.1 hs).mpr ha,(ib ho.2 hd.2 (by rw [lengthEq ha]; exact hs)).mpr hb⟩
  | zero => contradiction
  | loop b => exact solveSpec (by simp [depth] at hd; omega) hs
  | _ =>
    simp only [flat,Option.some.injEq]
    exact ⟨fun h => h ▸ straightRun _ rfl s hs,unique (straightRun _ rfl s hs)⟩

def evalFlat (p : P) (s : List Nat) (_o : ordinary p = true := by decide)
    (_d : depth p ≤ 1 := by decide) (_s : 0 < s.length := by decide) := flat p s

theorem evalFlat_spec (ho : ordinary p = true) (hd : depth p ≤ 1) (hs : 0 < s.length) :
    evalFlat p s ho hd hs = some t ↔ Runs p s t := flatSpec ho hd hs

end Rings
