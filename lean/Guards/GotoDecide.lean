import Guards.GotoSearch

namespace Jump
open Op Rings
variable {p : Code} {xs ys : Cells} {m : Mode} {s t : State}

theorem noJump (m : Mode) (p : Code) (xs : Cells) (h : jumps p = 0) :
    scan m p xs = none := by
  induction p generalizing xs with
  | nil => rfl
  | cons a p ih =>
    cases a <;> cases xs <;> simp [jumps,scan] at h ⊢ <;> exact ih _ h

private theorem monoScan (cond : m = .always ∨ m = .nz ∧ jumps p ≤ 1)
    (le' : leCells xs ys) (h : scan m p xs = some t) :
    ∃ u, scan m p ys = some u ∧ le t u := by
  induction p generalizing xs ys with
  | nil => contradiction
  | cons a p ih =>
    cases xs with
    | nil => cases a <;> contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        cases a with
        | inc => exact ih cond (Rings.mono .inc _ _ le') h
        | dec => exact ih cond (Rings.mono .dec _ _ le') h
        | turn => exact ih cond (Rings.mono .swap _ _ le') h
        | go q =>
          have hxy : x ≤ y := by simp [leCells] at le'; exact le'.1
          rw [scan] at h ⊢
          split at h
          · rename_i ht
            have hy : test m y := by
              rcases cond with rfl | ⟨rfl,_⟩ <;> simp [test] at * <;> omega
            cases h
            exact ⟨_,by rw [ite_eq_left hy],by simpa [le] using le'⟩
          · rcases cond with rfl | ⟨rfl,hj⟩
            · contradiction
            · simp [jumps] at hj
              rw [noJump _ _ _ (by omega)] at h
              contradiction

private theorem simOfScan {good : State → Bool}
    (lift : ∀ i j, i < j →
      let u := run (step m p) (0,xs) i
      let v := run (step m p) (0,xs) j
      good u → le u v → ∀ t, scan m (p.drop u.1) u.2 = some t →
      ∃ w, scan m (p.drop u.1) v.2 = some w ∧ le t w) :
    Sim (step m p) (0,xs) good := by
  intro i j hij hg hl h
  have aux := lift i j hij hg hl
  simp only [le,Bool.and_eq_true,beq_iff_eq] at hl
  rw [run,run,advance,advance]
  generalize run (step m p) (0,xs) i = u at aux hl h ⊢
  generalize run (step m p) (0,xs) j = v at aux hl ⊢
  unfold step at h ⊢
  rw [← hl.1]
  cases e : scan m (p.drop _) u.2 with
  | none => rw [e] at h; contradiction
  | some t =>
    obtain ⟨w,hw,hle⟩ := aux t e
    rw [hw]
    simp [le] at hle ⊢
    exact ⟨by rw [hle.1],hle.2⟩

def Simple (m : Mode) (p : Code) := m = .always ∨ m = .nz ∧ jumps p ≤ 1

private theorem allGood (m p xs) : Complete (step m p) (0,xs) (fun _ => true) :=
  complete (fun _ _ _ => ⟨0,fun _ _ => rfl⟩)

def decideSimple (m p xs) (_ : Simple m p) := decideRun (allGood m p xs)

theorem decideSimple_spec (h : Simple m p) :
    decideSimple m p xs h = true ↔ Halts m p xs := by
  apply decideRun_spec
  apply simOfScan
  intro i j hij u v _ hl t he
  simp [le] at hl
  apply monoScan _ hl.2 he
  rcases h with ha | ⟨hn,hj⟩
  · exact .inl ha
  · exact .inr ⟨hn,Nat.le_trans (dropJumps ..) hj⟩

-- A large cell stays positive throughout a scan. For JZ, keep track
-- of which of the two cells is large while the other agrees exactly.
private theorem pairScan (p : Code) (x y a : Nat) (hx : p.length < x) (hxy : x ≤ y) :
    (∀ t, scan .z p [a,x] = some t → ∃ w, scan .z p [a,y] = some w ∧ le t w) ∧
    (∀ t, scan .z p [x,a] = some t → ∃ w, scan .z p [y,a] = some w ∧ le t w) := by
  induction p generalizing x y a with
  | nil => simp [scan]
  | cons op p ih =>
    simp at hx
    cases op with
    | inc => exact ⟨(ih x y (a+1) (by omega) hxy).1,(ih (x+1) (y+1) a (by omega) (by omega)).2⟩
    | dec => exact ⟨(ih x y (a-1) (by omega) hxy).1,(ih (x-1) (y-1) a (by omega) (by omega)).2⟩
    | turn => exact ⟨(ih x y a (by omega) hxy).2,(ih x y a (by omega) hxy).1⟩
    | go q =>
      have h := ih x y a (by omega) hxy
      constructor
      · by_cases ha : a = 0
        · subst a
          simp [scan,test,le,leCells,hxy]
        · simpa only [scan,test,beq_iff_eq,ha,ite_false] using h.1
      · simpa only [scan,test,beq_iff_eq,show x ≠ 0 by omega,show y ≠ 0 by omega,ite_false] using h.2

private theorem singleScan (p : Code) (x y : Nat) (hx : p.length < x) (hxy : x ≤ y) :
    ∀ t, scan .nz p [x] = some t → ∃ w, scan .nz p [y] = some w ∧ le t w := by
  induction p generalizing x y with
  | nil => simp [scan]
  | cons op p ih =>
    simp at hx
    cases op with
    | inc => exact ih (x+1) (y+1) (by omega) (by omega)
    | dec => exact ih (x-1) (y-1) (by omega) (by omega)
    | turn => exact ih x y (by omega) hxy
    | go q => simp [scan,test,show x ≠ 0 by omega,show y ≠ 0 by omega,le,leCells,hxy]

private theorem zeroAfter {ys : Cells} (h : scan .z p ys = some t) : t.2.head? = some 0 := by
  induction p generalizing ys with
  | nil => contradiction
  | cons op p ih =>
    cases ys with
    | nil => cases op <;> contradiction
    | cons x xs =>
      cases op <;> simp only [scan] at h
      · exact ih h
      · exact ih h
      · exact ih h
      · split at h
        · rename_i ht; cases h; simpa [test] using ht
        · exact ih h

-- After one taken jump there is only one free coordinate.
inductive Thin : Mode → Cells → Prop where
  | one (x : Nat) : Thin .nz [x]
  | two (x y : Nat) : Thin .z [x,y]

def row : Mode → Nat → Cells
  | .nz,x => [x]
  | _,x => [0,x]

def big (p : Code) (s : State) := decide (p.length < s.2.sum)

private theorem rowAt (h : Thin m xs) (i : Nat) (hi : 1 ≤ i)
    (live : step m p (0,xs) ≠ none) :
    ∃ x, (run (step m p) (0,xs) i).2 = row m x := by
  have len := (runBounds m p xs i).2
  cases h with
  | one x =>
    generalize run (step .nz p) (0,[x]) i = u at len ⊢
    obtain ⟨a,l⟩ := u
    cases l with
    | nil => contradiction
    | cons x l => simp at len; subst l; exact ⟨x,rfl⟩
  | two x y =>
    have hz : (run (step .z p) (0,[x,y]) i).2.head? = some 0 := by
      clear len
      induction i with
      | zero => omega
      | succ i ih =>
        rw [run,advance]
        cases e : step .z p (run _ _ i) with
        | none =>
          cases i with
          | zero => contradiction
          | succ => exact ih (by omega)
        | some u =>
          unfold step at e
          obtain ⟨t,he,rfl⟩ := Option.map_eq_some_iff.mp e
          exact zeroAfter (t := t) he
    generalize run (step .z p) (0,[x,y]) i = u at hz len ⊢
    obtain ⟨a,l⟩ := u
    cases l with
    | nil => contradiction
    | cons v l =>
      cases l with
      | nil => simp at len
      | cons w l =>
        simp at hz len
        subst l; subst v; exact ⟨w,rfl⟩

private theorem rowSum (m x) : (row m x).sum = x := by cases m <;> simp [row]

private theorem thinComplete (p) (h : Thin m xs) : Complete (step m p) (0,xs) (big p) := by
  apply complete
  rintro r rfl nr
  have live : step m p (0,xs) ≠ none := by
    intro he
    apply nr 0 1 (by decide)
    simp [run,advance,he]
  let L := p.length
  let tag (s : State) := s.1 + (L+1)*s.2.sum
  apply eventuallyGood _ _ (L+(L+1)*L) tag _ _ nr
  · intro i _ hi
    have := (runBounds m p xs i).1
    simp [big] at hi
    exact Nat.add_le_add this (Nat.mul_le_mul_left _ hi)
  · intro i j hi hj _ _ e
    obtain ⟨x,hx⟩ := rowAt h i hi live
    obtain ⟨y,hy⟩ := rowAt h j hj live
    have ha := (runBounds m p xs i).1
    have hb := (runBounds m p xs j).1
    simp only [tag,hx,hy,rowSum,L] at e
    have eq : x = y := by
      rcases Nat.lt_trichotomy x y with lt|eq|gt
      · have := Nat.mul_le_mul_left (p.length+1) lt
        rw [Nat.mul_succ] at this
        omega
      · exact eq
      · have := Nat.mul_le_mul_left (p.length+1) gt
        rw [Nat.mul_succ] at this
        omega
    subst y
    exact Prod.ext (by omega) (hx.trans hy.symm)

def decideThin (m : Mode) (p : Code) (xs : Cells) (h : Thin m xs) := decideRun (thinComplete p h)

theorem decideThin_spec (h : Thin m xs) : decideThin m p xs h = true ↔ Halts m p xs := by
  apply decideRun_spec
  apply simOfScan
  intro i j hij u v hg hl t he
  have live : step m p (0,xs) ≠ none := by
    intro e
    have stop (n : Nat) : run (step m p) (0,xs) n = (0,xs) := by
      induction n <;> simp_all only [run,advance,Option.getD_none]
    have eq : step m p u = none := by rw [show u = _ from stop i,e]
    rw [step,he] at eq
    contradiction
  obtain ⟨y,hy⟩ := rowAt h j (by omega) live
  change v.2 = _ at hy
  have len := (runBounds m p xs i).2
  change u.2.length = _ at len
  have hd : (p.drop u.1).length ≤ p.length := by simp
  simp only [le,Bool.and_eq_true,beq_iff_eq,hy] at hl
  simp only [big,decide_eq_true_eq] at hg
  rw [hy]
  cases h with
  | one x =>
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp len
    rw [ha] at he hg hl
    simp [row,leCells] at hl hg
    exact singleScan _ a y (by omega) hl.2 t he
  | two x z =>
    have pair : ∃ a b, u.2 = [a,b] := by
      generalize u.2 = l at len ⊢
      cases l with
      | nil => simp at len
      | cons a l =>
        obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show l.length = 1 by simpa using len)
        exact ⟨a,b,by rw [hb]⟩
    obtain ⟨a,b,ha⟩ := pair
    rw [ha] at he hg hl
    simp [row,leCells] at hl hg
    rw [show a = 0 by omega] at he
    exact (pairScan _ b y 0 (by omega) (by omega)).1 t he

-- On one cell JZ always lands in [0]. Waiting for an exact repeat suffices.
private theorem oneZeroComplete (p : Code) (x : Nat) :
    Complete (step .z p) (0,[x]) (fun _ => false) := by
  apply complete
  rintro r rfl nr
  have zero (n : Nat) (hn : 1 ≤ n) : (run (step .z p) (0,[x]) n).2 = [0] := by
    cases n with
    | zero => omega
    | succ n =>
      have len := (runBounds .z p [x] (n+1)).2
      obtain ⟨y,e⟩ := List.length_eq_one_iff.mp len
      rw [e]
      have h := nr n (n+1) (by omega)
      rw [run,advance] at e h
      generalize run (step .z p) (0,[x]) n = s at e h
      rw [step] at h e
      cases he : scan .z (p.drop s.1) s.2 with
      | none => rw [he] at h; contradiction
      | some t =>
        rw [he] at e
        change t.2 = [y] at e
        have := zeroAfter he
        rw [e] at this
        simpa using this
  apply eventuallyGood _ (fun _ => false) p.length Prod.fst _ _ nr
  · intro i _ _; exact (runBounds ..).1
  · intro i j hi hj _ _ eq
    exact Prod.ext eq ((zero i hi).trans (zero j hj).symm)

def z1 (p : Code) (x : Nat) := decideRun (oneZeroComplete p x)

theorem z1_halts (p : Code) (x : Nat) : z1 p x = true ↔ Halts .z p [x] :=
  decideRun_spec _ (by intro i j _ h; contradiction)

end Jump
