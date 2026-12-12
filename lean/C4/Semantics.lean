/-!
# C4 semantics

A line-by-line transcription of the abstract machine in `src/C4.ml`.
Counters are natural numbers of arbitrary size (OCaml's Zarith `Z.t`, never negative).
The program is a zipper: `new` holds the commands still to run, `old` the ones already
run, most recent first. Loops move commands between the two lists with `seek`.
-/

namespace C4

inductive Cmd
  | I    -- `+` increment current register
  | D    -- `-` decrement current register down to 0
  | N    -- `>` select next register, wrapping around
  | T    -- `[` skip past matching `]` if current register is 0
  | J    -- `]` jump back to matching `[` if current register is not 0
  | Out  -- `.` write current register minus 1 as a byte, modulo 256
  | In   -- `,` read one byte plus 1 into current register, 0 at end of input
  deriving DecidableEq, Repr, Inhabited

open Cmd

/-- `char_of_nat n = Z.extract (Z.pred n) 0 8`: the low 8 bits of `n - 1` in two's complement. -/
def charOfNat (n : Nat) : Nat := (n + 255) % 256

structure Config where
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  new : List Cmd
  old : List Cmd
  input : List Nat   -- remaining input bytes
  output : List Nat  -- bytes written so far, most recent first
  deriving DecidableEq, Repr

/-- `let nesting close x = if x = close then -1 else if x = T || x = J then 1 else 0` -/
def nesting (close x : Cmd) : Int :=
  if x = close then -1 else if x = T ∨ x = J then 1 else 0

/-- `seek close depth (src, dst)`: move commands from `src` to `dst` until the matching `close`
(which is moved too), or until `src` runs out. -/
def seek (close : Cmd) : Int → List Cmd → List Cmd → List Cmd × List Cmd
  | _, [], dst => ([], dst)
  | depth, x :: src', dst =>
    if x = close ∧ depth = 0 then (src', x :: dst)
    else seek close (depth + nesting close x) src' (x :: dst)

def inc (n : Nat) : Nat := n + 1
def dec (n : Nat) : Nat := n - 1   -- `if n = 0 then n else Z.pred n`

/-- One transition of the machine (`transition` in `src/C4.ml`). -/
def step (c : Config) : Config :=
  let zero := c.r1 = 0
  match c.new with
  | [] => c
  | I :: new' => { c with r1 := inc c.r1, new := new', old := I :: c.old }
  | D :: new' => { c with r1 := dec c.r1, new := new', old := D :: c.old }
  | N :: new' => { c with r1 := c.r2, r2 := c.r3, r3 := c.r4, r4 := c.r1,
                          new := new', old := N :: c.old }
  | T :: new' =>
    if zero then
      let (n, o) := seek J 0 new' (T :: c.old)        -- fwd (seek J 0 (new', T::old))
      { c with new := n, old := o }
    else { c with new := new', old := T :: c.old }
  | J :: new' =>
    if zero then { c with new := new', old := J :: c.old }
    else
      let (o, n) := seek T 0 c.old c.new              -- back (seek T 0 (old, new))
      { c with new := n, old := o }
  | Out :: new' => { c with new := new', old := Out :: c.old, output := charOfNat c.r1 :: c.output }
  | In :: new' =>
    match c.input with
    | [] => { c with r1 := 0, new := new', old := In :: c.old }
    | b :: rest => { c with r1 := b + 1, new := new', old := In :: c.old, input := rest }

def halted (c : Config) : Prop := c.new = []
instance : DecidablePred halted := fun c => inferInstanceAs (Decidable (c.new = []))

def init (p : List Cmd) (input : List Nat := []) : Config :=
  { r1 := 0, r2 := 0, r3 := 0, r4 := 0, new := p, old := [], input := input, output := [] }

/-- `k` steps of the machine. -/
def iter : Nat → Config → Config
  | 0, c => c
  | k + 1, c => iter k (step c)

/-- The interpreter's step count: `p` halts after exactly `k` transitions. -/
def HaltsAt (p : List Cmd) (k : Nat) : Prop :=
  halted (iter k (init p)) ∧ ∀ j < k, ¬ halted (iter j (init p))

def parse (s : String) : List Cmd :=
  s.toList.filterMap fun
    | '+' => some I | '-' => some D | '>' => some N | '[' => some T
    | ']' => some J | '.' => some Out | ',' => some In | _ => none

/-- Run for at most `fuel` steps; `some k` if the program halts after exactly `k` steps. -/
def firstHalt (fuel : Nat) (c : Config) : Option Nat :=
  go fuel 0 c
where
  go : Nat → Nat → Config → Option Nat
    | fuel, k, c =>
      if c.new = [] then some k
      else match fuel with
        | 0 => none
        | f + 1 => go f (k + 1) (step c)

end C4
