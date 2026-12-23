# C4 in Lean

A Lean 4 formalisation of C4 with machine-checked busy beaver values BB(1) to BB(17). The
table, the statement and how the proofs work are in
[docs/busy_beaver_proofs.md](../docs/busy_beaver_proofs.md).

## Building

Lean 4.36, no dependencies:

    lake build

`C4Core` and `C4` are precompiled (`precompileModules`), so the checks over all programs run as
native code. Sizes 14 to 17 use every core while they build; on 8 cores, size 16 takes about 3
minutes and size 17 about 12. To keep the machine responsive, use
`taskset -c 0-7 nice -n 19 lake build`.

Run `lake build Guards` separately to check the proofs about
[loop guards](../docs/loop_guards.md), [loop nesting](../docs/loop_depth.md),
[fixed jumps](../docs/goto.md) and [computed jumps](../docs/computed_jumps.md).

## Files

- `C4/Semantics.lean`: the machine, transcribed line by line from `src/C4.ml`. It has
  the same zipper, the same `seek` and the same handling of unmatched brackets and I/O.
- `C4/Basic.lean`: lemmas about running the machine. Halting is permanent, step counts are
  unique, and `firstHalt` is correct.
- `C4/Zipper.lean`: the zipper always holds the whole program, so a position determines it.
- `C4/BusyBeaver.lean`: definitions (`IsBB`), the program generator (`allProgs_sound`) and
  `bbUpper_of_check`.
- `C4/Prefix.lean`, `C4/Suffix.lean`, `C4/Lead.lean`: the reductions. `Lead.lean` also has the
  bracket-matching facts for balanced programs.
- `C4/Cycler.lean`: the shifted-cycle checker and its search.
- `C4/Abstract.lean`: the abstract-interpretation checker (`absOK_sound`) and its search.
- `C4/Symbolic.lean`: symbolic execution over linear forms in `x, y, t`, where every step
  agrees with the real machine on a whole region (`sstep_sound`).
- `C4/Bouncer.lean`: loop acceleration (`accel_sound`), move replay and the certificate
  checker (`checkCert_sound`).
- `C4/Finder.lean`: the unverified certificate search. It handles one parameter, two
  parameters with tied counters, and residue-class families.
- `C4/Check.lean`: the per-program checks, the enumerators and `bbUpper_of_checkNF`.
- `C4/Results*.lean`, `C4/BB*/`: the theorems `bb1` … `bb17`. Sizes 13 to 17 are split into
  chunks so that they build in parallel.
- `C4/Lower.lean`: the lower bound BB(18) ≥ 433,988,378,195,796, by jumping over the
  champion's inner loop.
- `tools/gen_chunks.py`: writes `C4/Results<n>.lean` and the chunks in `C4/BB<n>/` for sizes
  14 and up.
- `tools/FinderTest.lean`, `tools/Profile.lean`: native executables for trying the finder and
  timing the checks.
- `Guards/MixedLoops.lean`, `Guards/ZeroOnly.lean`: the Minsky simulation
  with both guards and the halting decider for while-zero alone.
- `Guards/Depth.lean` compiles Minsky machines to depth 2 on three or four counters.
- `Guards/Flat.lean` and `Guards/FlatMixed.lean` decide halting at depth 1.
- `Guards/GotoResults.lean` collects the halting deciders and Minsky
  simulations for the variants with jumps instead of brackets.
- `Guards/Indirect.lean` proves a uniform time bound and decides halting
  for computed jumps on any finite ring.
- `Guards/Modulo.lean` decides halting for modulo jumps on one counter.
  `Guards/VirtualResults.lean` proves that the [two-counter compiler](../docs/modulo_jumps.md)
  preserves halting from arbitrary Minsky inputs and an all-zero target.
  `Guards.lean` checks examples and prints the axioms.
- `counters/`: a separate project, which depends on Mathlib, proving that C4 on two counters
  has decidable halting and that three counters are universal. See its README.
