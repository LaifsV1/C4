import C4.Check
open C4 Cmd

def time (label : String) (f : Unit → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let t1 ← IO.monoMsNow
  IO.println s!"{label}: {r} {t1 - t0}ms"

def main (args : List String) : IO Unit := do
  let n := args[0]!.toNat!; let B := args[1]!.toNat!
  let acc := [T, I, I]   -- prefix "++["
  let m := n - 3
  let pre := prefixNH3 8 100000
  time "full check" fun _ => allProgsS (checkProg3 B 8 100000) pre m 1 acc
  -- the same without the bouncer (false where it would be needed)
  time "no bouncer" fun _ => allProgsS (fun p => match firstHalt (min 200 (B+1)) (init p) with
    | some k => decide (k ≤ B)
    | none => cycle p 2000 || neverHalts p 8 100000 || true) pre m 1 acc
  time "no abs, no bouncer" fun _ => allProgsS (fun p => match firstHalt (min 200 (B+1)) (init p) with
    | some k => decide (k ≤ B)
    | none => cycle p 2000 || true) pre m 1 acc
  time "short runs only" fun _ => allProgsS (fun p => match firstHalt (min 200 (B+1)) (init p) with
    | some k => decide (k ≤ B)
    | none => true) (fun _ => false) m 1 acc
