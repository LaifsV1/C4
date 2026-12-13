import C4.Check
open C4 Cmd

def time (label : String) (f : Unit → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let t1 ← IO.monoMsNow
  IO.println s!"{label}: {r} {t1 - t0}ms"

def main (args : List String) : IO Unit := do
  let n := args[0]!.toNat!; let B := args[1]!.toNat!
  time s!"n={n} leading + only" fun _ => allProgsS (checkProg3 B 8 100000) (prefixNH3 8 100000) (n - 1) 0 [I]
