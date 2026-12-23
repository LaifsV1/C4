import Guards.GotoDecide

/-! A single JZ site on an arbitrary ring. After k passes the same
physical counter is tested again, where k is the number of cells. -/
namespace Jump.One
open Op
variable {p : Code} {xs ys : Cells}

def drive : Code → Cells → Cells
  | [],xs => xs
  | _,[] => []
  | inc::p,x::xs => drive p ((x+1)::xs)
  | dec::p,x::xs => drive p ((x-1)::xs)
  | turn::p,x::xs => drive p (xs ++ [x])
  | go _::_,xs => xs

def turns : Code → Nat
  | [] | go _::_ => 0
  | turn::p => turns p+1
  | _::p => turns p

def readCell (xs : Cells) (i : Nat) := xs[i % xs.length]?

private theorem rotate (x : Nat) (xs : Cells) (i : Nat) :
    readCell (xs ++ [x]) i = readCell (x::xs) (i+1) := by
  simp only [readCell,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  rw [← Nat.mod_add_mod i (xs.length+1) 1]
  have lt := Nat.mod_lt i (by omega : 0 < xs.length+1)
  by_cases h : i % (xs.length+1) < xs.length
  · rw [List.getElem?_append_left h,Nat.mod_eq_of_lt (by omega : i%(xs.length+1)+1 < xs.length+1)]
    rfl
  · rw [show i%(xs.length+1) = xs.length by omega,List.getElem?_append_right (by omega)]
    simp

private theorem update (x y : Nat) (xs ys : Cells) (g : Nat → Nat) (i : Nat)
    (len : xs.length = ys.length) (h : readCell (x::xs) i = readCell (y::ys) i) :
    readCell (g x::xs) i = readCell (g y::ys) i := by
  simp only [readCell,List.length_cons,len] at *
  generalize i%(ys.length+1) = j at h ⊢
  cases j <;> simp_all

theorem driveLen (p xs) : (drive p xs).length = xs.length := by
  induction p generalizing xs with
  | nil => rfl
  | cons op p ih => cases op <;> cases xs <;> simp [drive,ih]

private theorem dependency (p : Code) (i) (len : xs.length = ys.length)
    (h : readCell xs (i+turns p) = readCell ys (i+turns p)) :
    readCell (drive p xs) i = readCell (drive p ys) i := by
  induction p generalizing xs ys with
  | nil => exact h
  | cons op p ih =>
    cases xs with
    | nil =>
      have : ys = [] := by simpa using len.symm
      rw [this]
    | cons x xs =>
      cases ys with
      | nil => simp at len
      | cons y ys =>
        simp at len
        cases op with
        | go => exact h
        | inc => exact ih (by simp [len]) (update x y xs ys (·+1) _ len h)
        | dec => exact ih (by simp [len]) (update x y xs ys (·-1) _ len h)
        | turn =>
          simp only [turns,← Nat.add_assoc] at h
          apply ih (xs := xs++[x]) (ys := ys++[y]) (by simp [len])
          rw [rotate,rotate]
          exact h

def passes (p : Code) (xs : Cells) : Nat → Cells
  | 0 => xs
  | n+1 => drive p (passes p xs n)

theorem passesLen (p xs n) : (passes p xs n).length = xs.length := by
  induction n <;> simp_all [passes,driveLen]

private theorem depends (p : Code) (n i) (len : xs.length = ys.length)
    (h : readCell xs (i+n*turns p) = readCell ys (i+n*turns p)) :
    readCell (passes p xs n) i = readCell (passes p ys n) i := by
  induction n generalizing i with
  | zero => simpa [passes] using h
  | succ n ih =>
    rw [passes,passes]
    apply dependency _ _ (by simp [passesLen,len])
    apply ih
    rw [Nat.succ_mul,show i+(n*turns p + turns p)=i+turns p+n*turns p by omega] at h
    exact h

private theorem passesAdd (p xs i j) :
    passes p xs (i+j) = passes p (passes p xs i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (drive p) ih

theorem persist (p xs) (hz : ∀ i ≤ List.length xs, (passes p xs i).head? = some 0) :
    ∀ n, (passes p xs n).head? = some 0 := by
  have hn := hz 0 (Nat.zero_le _)
  change xs.head? = some 0 at hn
  have pos : 0 < xs.length := by cases xs <;> simp_all
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ xs.length
    · exact hz n h
    let i := n-xs.length
    have hi := ih i (by unfold i; omega)
    have hlen := passesLen p xs i
    have same := depends (xs := passes p xs i) (ys := xs) p xs.length 0 hlen (by
      simp only [readCell,hlen,Nat.add_mul_mod_self_left,Nat.zero_mod,← List.head?_eq_getElem?]
      exact hi.trans hn.symm)
    simp only [readCell,Nat.zero_mod,← List.head?_eq_getElem?,← passesAdd] at same
    rw [show i+xs.length=n by unfold i; omega] at same
    exact same.trans (hz _ (Nat.le_refl _))

def dest : Code → Nat
  | [] => 0
  | go q::_ => q
  | _::p => dest p

private theorem target (p : Code) (i : Nat) (h : jumps p ≤ 1) (hj : 0 < jumps (p.drop i)) :
    dest (p.drop i) = dest p := by
  induction p generalizing i with
  | nil => simp [jumps] at hj
  | cons op p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases op with
      | go =>
        have := dropJumps p i
        simp [jumps] at h hj
        omega
      | _ => exact ih i h hj

private theorem scanOne (hp : jumps p ≤ 1) (xs : Cells) :
    scan .z p xs = if 0 < jumps p ∧ (drive p xs).head? = some 0 then
      some (dest p,drive p xs) else none := by
  induction p generalizing xs with
  | nil => simp [scan,jumps]
  | cons op p ih =>
    cases xs with
    | nil => cases op <;> simp [scan,drive]
    | cons x xs =>
      cases op with
      | go =>
        simp [jumps] at hp
        simp [scan,drive,test,dest,jumps,noJump .z p _ hp]
      | inc => exact ih hp _
      | dec => exact ih hp _
      | turn => exact ih hp _

def address (p : Code) := min (dest p) p.length

theorem oneStep (hp : jumps p ≤ 1) (pc xs) :
    step .z p (pc,xs) =
      if 0 < jumps (p.drop pc) ∧ (drive (p.drop pc) xs).head? = some 0 then
        some (address p,drive (p.drop pc) xs) else none := by
  unfold step
  simp only [scanOne (Nat.le_trans (dropJumps p pc) hp)]
  split
  · rename_i h; rw [target p pc hp h.1]; rfl
  · rfl

def repeats (p : Code) (xs : Cells) : Bool :=
  let q := p.drop (address p)
  let d := drive p xs
  decide (0 < jumps q) && (List.range (d.length+1)).all fun i =>
    (passes q d i).head? == some 0

def decideOne (p xs) (_ : jumps p ≤ 1) := !repeats p xs

theorem decideOne_spec (hp : jumps p ≤ 1) :
    decideOne p xs hp = true ↔ Halts .z p xs := by
  let f := step .z p
  let r := run f (0,xs)
  let q := p.drop (address p)
  let d := drive p xs
  have eq : repeats p xs = true ↔ 0 < jumps q ∧
      ∀ i ≤ d.length, (passes q d i).head? = some 0 := by
    simp [repeats,q,d,Nat.lt_succ_iff]
  have first : f (0,xs) = if 0 < jumps p ∧ d.head? = some 0 then
      some (address p,d) else none := by simpa [f,d] using oneStep hp 0 xs
  have atQ (i : Nat) : f (address p,passes q d i) =
      if 0 < jumps q ∧ (passes q d (i+1)).head? = some 0 then
        some (address p,passes q d (i+1)) else none := oneStep hp _ _
  have aux : repeats p xs = true ↔ ¬ Halts .z p xs := by
    rw [eq]
    constructor
    · rintro ⟨hj,hz⟩
      have hh := persist q d hz
      have jp : 0 < jumps p := Nat.lt_of_lt_of_le hj (dropJumps ..)
      rw [ite_eq_left ⟨jp,hh 0⟩] at first
      have live (n) : f (r n) = some (address p,passes q d n) := by
        induction n with
        | zero => exact first
        | succ n ih =>
          change f ((f (r n)).getD (r n)) = _
          rw [ih,Option.getD_some,atQ,ite_eq_left ⟨hj,hh _⟩]
      rintro ⟨n,hn⟩
      cases (live n).symm.trans hn
    · intro hn
      have live (n) : f (r n) ≠ none := fun h => hn ⟨n,h⟩
      have all (n) : f (r n) = some (address p,passes q d n) ∧
          (passes q d n).head? = some 0 := by
        induction n with
        | zero =>
          split at first
          · rename_i h; exact ⟨first,h.2⟩
          · exact False.elim (live 0 first)
        | succ n ih =>
          have next : r (n+1) = (address p,passes q d n) := by
            change (f (r n)).getD _ = _
            rw [ih.1]; rfl
          have h := live (n+1)
          rw [next,atQ] at h ⊢
          split at h
          · rename_i hh; exact ⟨ite_eq_left hh,hh.2⟩
          · contradiction
      have j : 0 < jumps q := by
        have h := live 1
        change f ((f (r 0)).getD (r 0)) ≠ none at h
        rw [(all 0).1,Option.getD_some,atQ] at h
        split at h
        · rename_i ht; exact ht.1
        · contradiction
      exact ⟨j,fun i _ => (all i).2⟩
  simp only [decideOne,Bool.not_eq_true',← Bool.not_eq_true,aux,Classical.not_not]

end Jump.One
