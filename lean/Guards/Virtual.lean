import Guards.Modulo
import Guards.MixedLoops

/-! Two physical counters. The current counter comes first. One transition
executes straight-line instructions through the next @, or falls off the end.
The program is an ordinary list with no labels or operands. -/
namespace Virtual
open Indirect (Op Code)
open Indirect.Op

abbrev St := Nat × Nat × Nat

def scan (l : Nat) : Code → Nat → Nat → Option St
  | [], _, _ => none
  | inc::r, a,b => scan l r (a+1) b
  | dec::r, a,b => scan l r (a-1) b
  | turn::r, a,b => scan l r b a
  | jump::_, a,b => some (a%l,a,b)

def step (p : Code) (s : St) :=
  scan p.length (p.drop s.1) s.2.1 s.2.2

inductive Path (p : Code) : St → St → Prop
  | one {u v} : step p u = some v → Path p u v
  | trans {u v w} : Path p u v → Path p v w → Path p u w

inductive Stops (p : Code) : Nat → St → Prop
  | done {s} : step p s = none → Stops p 0 s
  | more {s t n} : step p s = some t → Stops p n t → Stops p (n+1) s

def Halts (p : Code) (s : St := (0,0,0)) := ∃ n, Stops p n s

variable {p : Code} {s t : St}

theorem Path.back (h : Path p s t) : Halts p t → Halts p s := by
  induction h with
  | one h =>
    rintro ⟨_,hh⟩
    exact ⟨_,.more h hh⟩
  | trans _ _ f g => exact fun hh => f (g hh)

theorem Path.forward (h : Path p s t) {n} (e : Stops p n s) :
    ∃ m, m < n ∧ Stops p m t := by
  induction h generalizing n with
  | one h =>
    cases e with
    | done he => simp [he] at h
    | more he rest =>
      rw [he] at h
      cases h
      exact ⟨_,Nat.lt_succ_self _,rest⟩
  | trans _ _ f g =>
    obtain ⟨_,lt,h⟩ := f e
    obtain ⟨_,lt',h'⟩ := g h
    exact ⟨_,Nat.lt_trans lt' lt,h'⟩

abbrev plus (n : Nat) := List.replicate n inc
abbrev minus (n : Nat) := List.replicate n dec
abbrev turns (n : Nat) := List.replicate n turn

@[simp] theorem adds (l n a b r) :
    scan l (plus n ++ r) a b = scan l r (a+n) b := by
  induction n generalizing a with
  | zero => simp [plus]
  | succ n ih =>
    rw [plus,List.replicate_succ,List.cons_append,scan,ih]
    congr 1; omega

@[simp] theorem subs (l n a b r) :
    scan l (minus n ++ r) a b = scan l r (a-n) b := by
  induction n generalizing a with
  | zero => simp [minus]
  | succ n ih =>
    rw [minus,List.replicate_succ,List.cons_append,scan,ih]
    congr 1; omega

@[simp] theorem even (l n a b r) :
    scan l (turns (2*n) ++ r) a b = scan l r a b := by
  induction n with
  | zero => simp [turns]
  | succ n ih =>
    rw [Nat.mul_succ,turns,List.replicate_succ,List.replicate_succ,
      List.cons_append,List.cons_append,scan,scan,ih]

def Has (p : Code) (i : Nat) (c : Code) := ∃ r, p.drop i = c ++ r

theorem Has.skip {i n : Nat} {c : Code} (h : Has p i c) :
    Has p (i+n) (c.drop n) := by
  obtain ⟨r,e⟩ := h
  by_cases hn : n ≤ c.length
  · exact ⟨r,by rw [← List.drop_drop,e,List.drop_append_of_le_length hn]⟩
  · rw [List.drop_eq_nil_of_le (by omega : c.length ≤ n)]
    exact ⟨_,rfl⟩

def val (m x a : Nat) := x*(m*m) + a

theorem addr {a m : Nat} (x : Nat) (h : a < m*m) : val m x a % (m*m) = a := by
  rw [val,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

-- Use an even run of turns as a table of entry points two slots apart.
def change (sub : Bool) (d : Nat) := if sub then minus d else plus d
def adjust (sub : Bool) (b d : Nat) := if sub then b-d else b+d

def ramp (m : Nat) (sub : Bool) (d : Nat) : Code :=
  [turn,jump] ++ turns (2*(m-1)) ++ minus 2 ++ [turn] ++ change sub d ++ [turn,jump]

theorem tick {m u d : Nat} {sub : Bool} (hr : Has p u (ramp m sub d))
    (hl : p.length = m*m) (hi : u+2*m < m*m)
    (x b i : Nat) (h : i < m) :
    Path p (u+2*(i+1),val m x (u+2*(i+1)),b)
      (u+2*i,val m x (u+2*i),adjust sub b d) := by
  have hh := hr.skip (n := 2*(i+1))
  obtain ⟨r,e⟩ := hh
  have split : ramp m sub d = ([turn,jump] ++ turns (2*i)) ++
      (turns (2*(m-1-i)) ++ minus 2 ++ [turn] ++ change sub d ++ [turn,jump]) := by
    have ed : turns (2*(m-1)) = turns (2*i) ++ turns (2*(m-1-i)) := by
      unfold turns
      rw [List.replicate_append_replicate,show 2*i+2*(m-1-i) = 2*(m-1) by omega]
    simp only [ramp,ed,List.append_assoc]
  have len : ([turn,jump] ++ turns (2*i)).length = 2*(i+1) := by
    simp [turns]; omega
  rw [split,← len,List.drop_left,len] at e
  apply Path.one
  have he : val m x (u+2*(i+1))-2 = val m x (u+2*i) := by unfold val; omega
  have ha := addr x (show u+2*i < m*m by omega)
  change scan p.length (p.drop (u+2*(i+1))) _ _ = _
  rw [hl,e]
  cases sub <;> simp only [List.append_assoc,List.cons_append,List.nil_append,even,
    subs,he,scan,change,adjust,Bool.false_eq_true,↓reduceIte,adds,ha]

theorem climb {m u d : Nat} {sub : Bool} (hr : Has p u (ramp m sub d))
    (hl : p.length = m*m) (hi : u+2*m < m*m)
    (x b i : Nat) (h : i ≤ m) :
    let z := adjust sub b (i*d)
    Path p (u+2*i,val m x (u+2*i),b) (z%(m*m),z,val m x u) := by
  induction i generalizing b with
  | zero =>
    obtain ⟨r,e⟩ := hr
    apply Path.one
    cases sub <;> simp [step,hl,e,ramp,scan,adjust]
  | succ i ih =>
    have eq : adjust sub b ((i+1)*d) = adjust sub (adjust sub b d) (i*d) := by
      rw [Nat.succ_mul]; cases sub <;> simp [adjust] <;> omega
    dsimp only
    rw [eq]
    exact (tick hr hl hi x b i h).trans (ih _ (by omega))


-- m turns of the timer start at u+2m. An entry at u+6m first
-- corrects the low digit of the operand, then drops into the timer.
def enter (m k : Nat) : Code :=
  [turn] ++ plus k ++ [turn] ++ minus (4*m) ++ [jump]

theorem timer {m u d k : Nat} {sub : Bool} (hr : Has p u (ramp m sub d))
    (he : Has p (u+6*m) (enter m k)) (hl : p.length = m*m)
    (hi : u+6*m < m*m) (x b : Nat) :
    let z := adjust sub (b+k) (m*d)
    Path p (u+6*m,val m x (u+6*m),b) (z%(m*m),z,val m x u) := by
  refine Path.trans (.one ?_) (climb hr hl (by omega) x (b+k) m (by omega))
  obtain ⟨r,e⟩ := he
  have eq : val m x (u+6*m)-4*m = val m x (u+2*m) := by unfold val; omega
  have ha := addr x (show u+2*m < m*m by omega)
  simp only [step,e,hl,enter,List.append_assoc,List.cons_append,List.nil_append,scan,
    adds,subs,eq,ha]

-- Write instruction sequences at absolute positions and pad gaps with +.
inductive Plan
  | put (atPC : Nat) (code : Code)
  | seq (left right : Plan)
  | empty

namespace Plan

def Fits (lo hi : Nat) : Plan → Prop
  | empty => lo ≤ hi
  | put i c => lo ≤ i ∧ i+c.length ≤ hi
  | seq l r => ∃ j, Fits lo j l ∧ Fits j hi r

def In (p : Code) : Plan → Prop
  | empty => True
  | put i c => Has p i c
  | seq l r => In p l ∧ In p r

-- Emit to the right of an existing prefix.
def append (pre : Code) : Plan → Code
  | empty => pre
  | put i c => pre ++ plus (i-pre.length) ++ c
  | seq l r => append (append pre l) r

theorem emit {lo hi : Nat} {a : Plan} (h : Fits lo hi a)
    (pre : Code) (hp : pre.length ≤ lo) :
    (append pre a).length ≤ hi ∧ ∃ more, append pre a = pre ++ more ∧
      ∀ tail, In (append pre a ++ tail) a := by
  induction a generalizing pre lo hi with
  | empty =>
    simp [Fits] at h
    exact ⟨Nat.le_trans hp h,[],by simp [append],by simp [In]⟩
  | put i c =>
    simp [Fits] at h
    refine ⟨by simp [append,plus]; omega,plus (i-pre.length) ++ c,by simp [append],?_⟩
    intro tail
    refine ⟨tail,?_⟩
    have e : (pre ++ plus (i-pre.length)).length = i := by simp [plus]; omega
    rw [append,List.append_assoc]
    simpa only [e] using (List.drop_left (l₁ := pre ++ plus (i-pre.length)) (l₂ := c ++ tail))
  | seq l r il ir =>
    obtain ⟨j,hl,hr⟩ := h
    obtain ⟨le,u,eu,hu⟩ := il hl pre hp
    obtain ⟨le',v,ev,hv⟩ := ir hr _ le
    refine ⟨le',u++v,by rw [append,ev,eu,List.append_assoc],fun t => ⟨?_,hv t⟩⟩
    rw [append,ev,List.append_assoc]
    exact hu _

def fill (n : Nat) (a : Plan) : Code :=
  let c := append [] a
  c ++ plus (n-c.length)

theorem sound {n : Nat} {a : Plan} (h : Fits 0 n a) :
    (fill n a).length = n ∧ In (fill n a) a := by
  obtain ⟨le,_,_,e⟩ := emit h [] (by simp)
  exact ⟨by simp [fill,plus]; omega,e _⟩

end Plan
end Virtual
