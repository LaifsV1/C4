# C4 in Lean

A Lean 4 formalisation of C4 with machine-checked busy beaver values.
Build it with `lake build` (Lean 4.36, no dependencies). The checkers (`C4Core`) are precompiled
(`precompileModules`), so the checks over all programs run as native code. Sizes up to 15 take
about 15 minutes on 24 cores; sizes 16 and 17 take a few hours.

## What is proved

`IsBB n B`: among programs of `n` commands from `+ - > [ ]` with matched brackets, started on
zero counters, every program that halts takes at most `B` steps, and one takes exactly `B`.
A step is one transition of the interpreter.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| BB(n) | 1 | 2 | 3 | 4 | 8 | 12 | 16 | 20 | 24 | 30 | 36 | 42 | 101 | 266 | 279 |

## How a value is proved

Every balanced program of size `n` is generated (the generator is proved complete), and each one
passes one of three checks:

1. **It halts within `B` steps.** It's run until it stops.
2. **Abstract interpretation shows it never halts.** Counters are abstracted to `0…K` or "more
   than K". A closed set of abstract states with no halted state proves it.
3. **An inductive certificate shows it never halts.** The certificate is a family of patterns
   at loop heads, with counters linear in parameters `x, y`. Each pattern reaches another one
   with the parameters mapped affinely, and a real run reaches one of them. The checker
   replays the symbolic run, including loop accelerations: a loop that runs `k(x, y)` times is
   jumped over in one move, proved by induction on the iteration count.

The abstract sets and the certificates are found by unverified search code. Only the checkers
are trusted, and their soundness is proved.

## Files

- `C4/Semantics.lean`: the machine, transcribed line by line from `src/C4.ml`. It has
  the same zipper, the same `seek` and the same handling of unmatched brackets and I/O.
- `C4/Basic.lean`: lemmas about running the machine. Halting is permanent, step counts are
  unique, and `firstHalt` is correct.
- `C4/Zipper.lean`: the zipper always holds the whole program, so a position determines it.
- `C4/Abstract.lean`: the abstract-interpretation checker (`absOK_sound`) and its search.
- `C4/BusyBeaver.lean`: definitions, the program generator (`allProgs_sound`) and
  `bbUpper_of_check`.
- `C4/Symbolic.lean`: symbolic execution over linear forms in `x, y, t`, where every step
  agrees with the real machine on a whole region (`sstep_sound`).
- `C4/Bouncer.lean`: loop acceleration (`accel_sound`), move replay and the certificate
  checker (`checkCert_sound`).
- `C4/Finder.lean`: the unverified certificate search, ported from the Python provers.
  It handles one parameter, two parameters with tied counters, and residue-class families.
- `C4/Check.lean`: the per-program check combining all three methods.
- `C4/Results*.lean`, `C4/BB*/`: the theorems `bb1` … `bb15`. Large sizes are split into
  chunks so that they build in parallel.
- `tools/FinderTest.lean`: a native executable for trying the finder on a list of programs.

## What is trusted

- **The checks run as compiled code.** The checks over all programs use `native_decide`,
  so they trust Lean's compiler as well as its kernel. `#print axioms C4.bb15` lists them
  next to `propext`, `Classical.choice` and `Quot.sound`. The soundness theorems
  themselves use only those three standard axioms.
- **The semantics are transcribed, not linked.** `Semantics.lean` is copied by hand from
  `src/C4.ml`; nothing machine-checks the link between them. As a check, its step counts
  match an instrumented copy of the interpreter on the champions, including 5,983,244
  steps for `+[>++[->+++>-]+>>]`.
