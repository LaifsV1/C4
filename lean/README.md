# C4 in Lean

A Lean 4 formalisation of C4 with machine-checked busy beaver values.
Build it with `lake build` (Lean 4.36, no dependencies). Both libraries are precompiled
(`precompileModules`), so the checks over all programs run as native code. Sizes 14 to 17 use
every core while they build; on 8 cores, size 16 takes about 3 minutes and size 17 about 12.
To keep the machine responsive, use `taskset -c 0-7 nice -n 19 lake build`.

## What is proved

`IsBB n B`: among programs of `n` commands from `+ - > [ ]` with matched brackets, started on
zero counters, every program that halts takes at most `B` steps, and one takes exactly `B`.
A step is one transition of the interpreter.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| BB(n) | 1 | 2 | 3 | 4 | 8 | 12 | 16 | 20 | 24 | 30 | 36 | 42 | 101 | 266 | 279 | 1633 | 18796 |

## How a value is proved

Every balanced program of size `n` is generated (the generator is proved complete). Proved
reductions skip most of them:

- **Programs starting with `-`, `>` or `[`.** On zero counters a leading `-` or `>` changes
  nothing, and a leading `[` skips to its matching `]`, so these run one step longer than a
  smaller program (`lead_DN`, `lead_T`). Only programs starting with `+` are checked.
- **Non-halting prefixes.** If a prefix never halts on its own, no program starting with it
  halts (`prefix_nonhalt`), so the whole subtree is settled at once.
- **Programs ending in `+ - >`** halt at most one step after the program without that last
  command (`suffix_bound`), so they're covered by `BB(n - 1) + 1`. Only programs ending in `]`
  are checked.

Each remaining program passes one of these checks:

1. **It halts within `B` steps.** It's run until it stops.
2. **A shifted cycle shows it never halts.** The run reaches the same position with every counter
   equal or larger, and no growing counter is tested at zero in between (`cycleOK_sound`).
3. **Abstract interpretation shows it never halts.** Counters are abstracted to `0…K` or "more
   than K". A closed set of abstract states with no halted state proves it.
4. **An inductive certificate shows it never halts.** The certificate is a family of patterns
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
- `C4/Prefix.lean`, `C4/Suffix.lean`, `C4/Lead.lean`: the reductions. `Lead.lean` also has the
  bracket-matching facts for balanced programs.
- `C4/Cycler.lean`: the shifted-cycle checker and its search.
- `C4/Check.lean`: the per-program checks, the enumerators and `bbUpper_of_checkNF`.
- `C4/Results*.lean`, `C4/BB*/`: the theorems `bb1` … `bb17`. Large sizes are split into
  chunks so that they build in parallel.
- `tools/`: native executables for trying the finder and timing the checks.

## What is trusted

- **The checks run as compiled code.** The checks over all programs use `native_decide`,
  so they trust Lean's compiler as well as its kernel. `#print axioms C4.bb17` lists them
  next to `propext`, `Classical.choice` and `Quot.sound`. The soundness theorems
  themselves use only those three standard axioms.
- **The semantics are transcribed, not linked.** `Semantics.lean` is copied by hand from
  `src/C4.ml`; nothing machine-checks the link between them. As a check, its step counts
  match an instrumented copy of the interpreter on the champions, including 5,983,244
  steps for `+[>++[->+++>-]+>>]`.
