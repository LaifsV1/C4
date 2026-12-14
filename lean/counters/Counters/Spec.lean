/-!
# The machine: C4 on a ring of two counters

This file is the specification; everything else is proof. It follows `C4/Semantics.lean`
in the parent project, with two counters instead of four and without I/O:
`r1` is the current counter, `>` rotates the ring of two (so it swaps `r1` and `r2`),
and loops jump with the same `seek`.

A program is balanced when it is the flattening of a syntax tree (`Prog`), i.e. its
brackets match.
-/

namespace Counters

inductive Cmd
  | I    -- `+` increment current counter
  | D    -- `-` decrement current counter down to 0
  | N    -- `>` select the other counter
  | T    -- `[` skip past matching `]` if current counter is 0
  | J    -- `]` jump back to matching `[` if current counter is not 0
  deriving DecidableEq, Repr

open Cmd

structure Config where
  r1 : Nat
  r2 : Nat
  new : List Cmd
  old : List Cmd
  deriving DecidableEq, Repr

def nesting (close x : Cmd) : Int :=
  if x = close then -1 else if x = T ∨ x = J then 1 else 0

def seek (close : Cmd) : Int → List Cmd → List Cmd → List Cmd × List Cmd
  | _, [], dst => ([], dst)
  | depth, x :: src', dst =>
    if x = close ∧ depth = 0 then (src', x :: dst)
    else seek close (depth + nesting close x) src' (x :: dst)

def step (c : Config) : Config :=
  let zero := c.r1 = 0
  match c.new with
  | [] => c
  | I :: new' => { c with r1 := c.r1 + 1, new := new', old := I :: c.old }
  | D :: new' => { c with r1 := c.r1 - 1, new := new', old := D :: c.old }
  | N :: new' => { c with r1 := c.r2, r2 := c.r1, new := new', old := N :: c.old }
  | T :: new' =>
    if zero then
      let (n, o) := seek J 0 new' (T :: c.old)
      { c with new := n, old := o }
    else { c with new := new', old := T :: c.old }
  | J :: new' =>
    if zero then { c with new := new', old := J :: c.old }
    else
      let (o, n) := seek T 0 c.old c.new
      { c with new := n, old := o }

def halted (c : Config) : Prop := c.new = []

def iter : Nat → Config → Config
  | 0, c => c
  | k + 1, c => iter k (step c)

/-- Program `p` halts when started with `c` in the current counter and `o` in the other. -/
def Halts (p : List Cmd) (c o : Nat) : Prop :=
  ∃ k, halted (iter k ⟨c, o, p, []⟩)

/-- Syntax trees of balanced programs. -/
inductive Prog
  | nil
  | inc (p : Prog)
  | dec (p : Prog)
  | swap (p : Prog)
  | loop (body rest : Prog)
  deriving DecidableEq, Repr

def Prog.flat : Prog → List Cmd
  | nil => []
  | inc p => I :: p.flat
  | dec p => D :: p.flat
  | swap p => N :: p.flat
  | loop b p => T :: b.flat ++ J :: p.flat

def Balanced (p : List Cmd) : Prop := ∃ t : Prog, t.flat = p

end Counters
