import Counters.Spec
import Mathlib.Logic.Function.Iterate

/-!
# Specification: C4 on a ring of `k` counters, and Minsky machines

`RConfig` is the machine of `Spec.lean` with `k` counters in a list instead of two:
the head is the current counter and `>` rotates the list by one, exactly as `>` rotates
`r1 … r4` in `C4/Semantics.lean`. With `k = 4` this is C4 without I/O.

A two-counter Minsky machine is a list of instructions; state `q` runs `prog[q]`, and a
state past the end of the list is halted. Minsky showed these machines are universal.
-/

namespace Counters
open Cmd

/-- `>` on a ring: the next counter becomes current, the old current goes to the back. -/
def rot1 : List Nat → List Nat
  | [] => []
  | x :: r => r ++ [x]

structure RConfig where
  regs : List Nat
  new : List Cmd
  old : List Cmd

def rstep (c : RConfig) : RConfig :=
  let zero := c.regs.headD 0 = 0
  match c.new with
  | [] => c
  | I :: new' => { c with regs := c.regs.modifyHead (· + 1), new := new', old := I :: c.old }
  | D :: new' => { c with regs := c.regs.modifyHead (· - 1), new := new', old := D :: c.old }
  | N :: new' => { c with regs := rot1 c.regs, new := new', old := N :: c.old }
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

def riter : Nat → RConfig → RConfig
  | 0, c => c
  | n + 1, c => riter n (rstep c)

/-- Program `p` halts on a ring of `k` counters started at 0. -/
def RHalts (k : Nat) (p : List Cmd) : Prop :=
  ∃ n, (riter n ⟨List.replicate k 0, p, []⟩).new = []

/-! ## Two-counter Minsky machines -/

inductive Ins
  | inc (r : Bool) (q : Nat)          -- add 1 to register `r`, go to `q`
  | dec (r : Bool) (q z : Nat)        -- if register `r` is 0 go to `z`, else subtract 1 and go to `q`

/-- State, register `false`, register `true`. -/
abbrev MState := Nat × Nat × Nat

def reg (r : Bool) (s : MState) : Nat := if r then s.2.2 else s.2.1
def setReg (r : Bool) (v : Nat) (s : MState) : MState := if r then (s.1, s.2.1, v) else (s.1, v, s.2.2)

def mstep (prog : List Ins) (s : MState) : MState :=
  match prog[s.1]? with
  | none => s
  | some (.inc r q) => (q, (setReg r (reg r s + 1) s).2)
  | some (.dec r q z) => if reg r s = 0 then (z, s.2) else (q, (setReg r (reg r s - 1) s).2)

/-- The machine halts from state 0 with registers `a` and `b`. -/
def MHalts (prog : List Ins) (a b : Nat) : Prop :=
  ∃ n, prog.length ≤ ((mstep prog)^[n] (0, a, b)).1

end Counters
