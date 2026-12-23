import Init

/-! Bracket-free C4. A single guard is used at every jump site.
    One transition runs to the next taken jump, or off the end. -/
namespace Jump

inductive Op
  | inc | dec | turn | go (target : Nat)
  deriving DecidableEq, Repr
open Op

inductive Mode | always | nz | z
  deriving DecidableEq, Repr

def test : Mode → Nat → Bool
  | .always, _ => true
  | .nz, x => x != 0
  | .z, x => x == 0

abbrev Code := List Op
abbrev Cells := List Nat
abbrev State := Nat × Cells

def scan (m : Mode) : Code → Cells → Option State
  | [], _ => none
  | _, [] => none
  | inc::p, x::xs => scan m p ((x+1)::xs)
  | dec::p, x::xs => scan m p ((x-1)::xs)
  | turn::p, x::xs => scan m p (xs ++ [x])
  | go q::p, x::xs => if test m x then some (q,x::xs) else scan m p (x::xs)

-- All out-of-range addresses denote the end.
def step (m : Mode) (p : Code) (s : State) :=
  (scan m (p.drop s.1) s.2).map fun t => (min t.1 p.length,t.2)

def atPC (p : Code) (pc : Nat) (d : Cells) : State := (min pc p.length,d)

theorem readAt (m p pc d) :
    step m p (atPC p pc d) =
      (scan m (p.drop pc) d).map (fun t => atPC p t.1 t.2) := by
  have eq : p.drop (min pc p.length) = p.drop pc := by
    by_cases h : pc ≤ p.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]
  simp [step,atPC,eq]

abbrev Next := State → Option State

def advance (f : Next) (s : State) := (f s).getD s

def run (f : Next) (s : State) : Nat → State
  | 0 => s
  | n+1 => advance f (run f s n)

def Stops (f : Next) (s : State) := ∃ n, f (run f s n) = none
def Halts (m : Mode) (p : Code) (xs : Cells) := Stops (step m p) (0,xs)

variable {m : Mode} {p : Code} {s t : State} {f : Next}

theorem run_succ (f : Next) (s : State) (n) :
    run f s (n+1) = run f (advance f s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (advance f) ih

theorem afterStep (h : f s = some t) (n) : run f s (n+1) = run f t n := by
  rw [run_succ,advance,h]; rfl

theorem scanLen {xs : Cells} (h : scan m p xs = some t) : t.2.length = xs.length := by
  induction p generalizing xs with
  | nil => simp [scan] at h
  | cons a p ih =>
    cases xs with
    | nil => cases a <;> simp [scan] at h
    | cons x xs =>
      cases a <;> simp only [scan] at h
      · simpa using ih h
      · simpa using ih h
      · simpa using ih h
      · split at h
        · cases h; rfl
        · exact ih h

theorem runBounds (m : Mode) (p : Code) (xs : Cells) (n : Nat) :
    (run (step m p) (0,xs) n).1 ≤ p.length ∧
    (run (step m p) (0,xs) n).2.length = xs.length := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,advance,step]
    cases e : scan m _ _ with
    | none => exact ih
    | some t => exact ⟨Nat.min_le_right ..,(scanLen e).trans ih.2⟩

def jumps : Code → Nat
  | [] => 0
  | go _::p => jumps p + 1
  | _::p => jumps p

theorem dropJumps (p : Code) (i) : jumps (p.drop i) ≤ jumps p := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i
      cases a <;> simp [jumps] <;> omega
end Jump
