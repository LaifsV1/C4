import Guards.MixedLoops
import Guards.Goto

/-! Compile each Minsky instruction to nine slots. A taken jump
lands on a block boundary or inside the same block for a second jump.
Padding is unreachable. The target has no unconditional jump opcode. -/
namespace Jump.Compiler
open Op
open Mixed (Ins MState mstep iterate)

inductive Target | nz2 | nz3 | z3
  deriving Repr, DecidableEq
open Target

def mode : Target → Mode
  | z3 => .z
  | _ => .nz

def data (v : Target) (x y : Nat) : Cells :=
  match v with
  | nz2 => [x+1,y]
  | nz3 => [x+1,y,0]
  | z3 => [0,x,y]

def addr (base q : Nat) := base + 9*q

-- For JNZ store x+1 at entry. Undo the bias before a zero test.
-- For JZ keep a third cell permanently at zero.
def raw (v : Target) (base pc : Nat) (i : Ins) : Code :=
  let j := fun q => go (addr base q)
  let localAt := fun k => go (addr base pc + k)
  match v,i with
  | nz2,.inc false q | nz3,.inc false q => [inc,j q]
  | nz2,.inc true q => [turn,inc,turn,j q]
  | nz3,.inc true q => [turn,inc,turn,turn,j q]
  | nz2,.dec false q z | nz3,.dec false q z =>
    [dec,localAt 4,inc,j z,dec,inc,j q]
  | nz2,.dec true q z =>
    [turn,localAt 4,turn,j z,dec,turn,j q]
  | nz3,.dec true q z =>
    [turn,localAt 5,turn,turn,j z,dec,turn,turn,j q]
  | z3,.inc false q => [turn,inc,turn,turn,j q]
  | z3,.inc true q => [turn,turn,inc,turn,j q]
  | z3,.dec false q z => [turn,localAt 6,dec,turn,turn,j q,turn,turn,j z]
  | z3,.dec true q z => [turn,turn,localAt 6,dec,turn,j q,turn,j z]

def block (v : Target) (base pc : Nat) (i : Ins) : Code :=
  let r := raw v base pc i
  r ++ List.replicate (9-r.length) inc

theorem blockLen (v base pc i) : (block v base pc i).length = 9 := by
  cases v <;> cases i with
  | inc r q | dec r q _ => cases r <;> simp [block,raw]

def assemble (v : Target) (base : Nat) : Nat → List Ins → Code
  | _,[] => []
  | pc,i::is => block v base pc i ++ assemble v base (pc+1) is

theorem fetch (v base k pc prog) :
    (assemble v base k prog).drop (9*pc) =
      match prog[pc]? with
      | none => []
      | some i => block v base (k+pc) i ++ assemble v base (k+pc+1) (prog.drop (pc+1)) := by
  induction prog generalizing k pc with
  | nil => simp [assemble]
  | cons i is ih =>
    cases pc with
    | zero => simp [assemble]
    | succ pc =>
      rw [assemble,show 9*(pc+1) = (block v base k i).length + 9*pc by rw [blockLen]; omega,
        ← List.drop_drop,List.drop_append_length,ih]
      simp [show k+1+pc=k+(pc+1) by omega]

def Link (f : Next) (s t : State) :=
  f s = some t ∨ ∃ u, f s = some u ∧ f u = some t

def action (i : Ins) (x y : Nat) : MState :=
  match i with
  | .inc false q => (q,x+1,y)
  | .inc true q => (q,x,y+1)
  | .dec false q z => if x = 0 then (z,x,y) else (q,x-1,y)
  | .dec true q z => if y = 0 then (z,x,y) else (q,x,y-1)

def encode (v : Target) (p : Code) (base : Nat) (s : MState) :=
  atPC p (addr base s.1) (data v s.2.1 s.2.2)

private theorem localRead {p : Code} {pc : Nat} {b : Code} (h : p.drop pc = b)
    (m k d) :
    step m p (atPC p (pc+k) d) =
      (scan m (b.drop k) d).map (fun t => atPC p t.1 t.2) := by
  rw [readAt,← List.drop_drop,h]

theorem blockStep {p : Code} {v base pc i rest}
    (h : p.drop (addr base pc) = block v base pc i ++ rest) (x y : Nat) :
    Link (step (mode v) p) (encode v p base (pc,x,y)) (encode v p base (action i x y)) := by
  unfold Link encode
  simp only [readAt,h]
  cases v <;> cases i with
  | inc r q =>
    cases r <;> left <;> simp [block,raw,mode,action,data,scan,test]
  | dec r q z =>
    cases r <;> cases x <;> cases y <;>
      simp [block,raw,mode,action,data,scan,test,Option.map] at *
    all_goals
      right
      rw [localRead h]
      simp [scan,test]

def init (v : Target) (x y : Nat) : Code :=
  let plus := fun n => List.replicate n inc
  match v with
  | nz2 => plus (x+1) ++ [turn] ++ plus y ++ [turn]
  | nz3 => plus (x+1) ++ [turn] ++ plus y ++ [turn,turn]
  | z3 => [turn] ++ plus x ++ [turn] ++ plus y ++ [turn]

def zeros : Target → Cells
  | nz2 => [0,0]
  | _ => [0,0,0]

def compile (v : Target) (prog : List Ins) (x y : Nat) :=
  let pre := init v x y
  pre ++ assemble v pre.length 0 prog

private theorem initPlus (m : Mode) (n x : Nat) (xs : Cells) (p : Code) :
    scan m (List.replicate n inc ++ p) (x::xs) = scan m p ((x+n)::xs) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,scan,ih,show x+1+n=x+(n+1) by omega]

theorem initScan (v x y p) :
    scan (mode v) (init v x y ++ p) (zeros v) = scan (mode v) p (data v x y) := by
  cases v <;> simp only [init,zeros,data,List.append_assoc,List.cons_append,List.nil_append,
    initPlus,scan,Nat.zero_add]

variable {f : Next} {s t : State}

theorem firstEq (h : f s = f t) : Stops f s ↔ Stops f t := by
  cases hs : f s with
  | none => exact ⟨fun _ => ⟨0,h.symm.trans hs⟩,fun _ => ⟨0,hs⟩⟩
  | some u =>
    have ht := h.symm.trans hs
    have e (i) : f (run f s i) = f (run f t i) := by
      cases i with
      | zero => exact h
      | succ i => rw [afterStep hs,afterStep ht]
    unfold Stops
    simp only [e]

private theorem single (h : f s = some t) (ht : Stops f t) : Stops f s := by
  obtain ⟨n,hn⟩ := ht
  exact ⟨n+1,by rw [afterStep h,hn]⟩

private theorem shorter {n} (h : f s = some t) (hn : f (run f s n) = none) :
    ∃ k < n, f (run f t k) = none := by
  cases n with
  | zero => rw [run,h] at hn; contradiction
  | succ i => rw [afterStep h] at hn; exact ⟨i,by omega,hn⟩

private theorem simulate (prog : List Ins) (f : Next) (E : MState → State)
    (stop : ∀ s : MState, prog.length ≤ s.1 → f (E s) = none)
    (live : ∀ s : MState, s.1 < prog.length → Link f (E s) (E (mstep prog s))) (s : MState) :
    Stops f (E s) ↔ Mixed.Halts prog s := by
  constructor
  · rintro ⟨n,hn⟩
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      by_cases endp : prog.length ≤ s.1
      · exact ⟨0,endp⟩
      obtain ⟨k,hk,h⟩ : ∃ k < n, f (run f (E (mstep prog s)) k) = none := by
        rcases live s (by omega) with h | ⟨u,h,h'⟩
        · exact shorter h hn
        obtain ⟨l,hl,e⟩ := shorter h hn
        obtain ⟨k,hk,e'⟩ := shorter h' e
        exact ⟨k,by omega,e'⟩
      obtain ⟨i,hi⟩ := ih k hk _ h
      exact ⟨i+1,hi⟩
  · rintro ⟨n,hn⟩
    induction n generalizing s with
    | zero => exact ⟨0,stop s hn⟩
    | succ n ih =>
      by_cases endp : prog.length ≤ s.1
      · exact ⟨0,stop s endp⟩
      have hh := ih (mstep prog s) hn
      rcases live s (by omega) with h | ⟨u,h,h'⟩
      · exact single h hh
      · exact single h (single h' hh)

theorem universal (v : Target) (prog : List Ins) (x y : Nat) :
    Halts (mode v) (compile v prog x y) (zeros v) ↔ Mixed.Halts prog (0,x,y) := by
  let pre := init v x y
  let base := pre.length
  let p := compile v prog x y
  have read (pc) : p.drop (addr base pc) = (assemble v base 0 prog).drop (9*pc) := by
    change (pre ++ _).drop (pre.length+9*pc) = _
    rw [← List.drop_drop,List.drop_append_length]
  have entry : step (mode v) p (0,zeros v) =
      step (mode v) p (encode v p base (0,x,y)) := by
    unfold encode
    rw [readAt,read]
    change (scan (mode v) (pre ++ assemble v base 0 prog) (zeros v)).map _ = _
    rw [show pre = init v x y from rfl,initScan]
    rfl
  unfold Halts
  rw [firstEq entry]
  apply simulate
  · rintro ⟨pc,a,b⟩ h
    change prog.length ≤ pc at h
    unfold encode
    simp only [readAt,read,fetch,List.getElem?_eq_none h,scan,Option.map]
  · rintro ⟨pc,a,b⟩ h
    change pc < prog.length at h
    have eq := read pc
    rw [fetch,List.getElem?_eq_getElem h] at eq
    simp only [Nat.zero_add] at eq
    have ea : mstep prog (pc,a,b) = action prog[pc] a b := by
      simp only [mstep,List.getElem?_eq_getElem h]
      cases prog[pc] with
      | inc r q | dec r q _ => cases r <;> rfl
    rw [ea]
    exact blockStep eq a b
end Jump.Compiler
