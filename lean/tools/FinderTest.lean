import C4.Finder
open C4

def main (args : List String) : IO Unit := do
  let progs := (← IO.FS.lines args[0]!).toList.filter (· ≠ "")
  let mut bad := #[]
  for s in progs do
    let t0 ← IO.monoMsNow
    let ok := bouncer (parse s)
    let t1 ← IO.monoMsNow
    if !ok then bad := bad.push s
    if t1 - t0 > 2000 then IO.println s!"slow {s} {t1 - t0}ms ok={ok}"
  IO.println s!"{progs.length} tested, unproved {bad.size}: {bad.toList}"
