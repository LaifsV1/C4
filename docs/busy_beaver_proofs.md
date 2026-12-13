# Busy beaver values proved in Lean

Every value in this table is a Lean theorem `IsBB n B`, checked by `lake build` in
[`lean/`](../lean/). The search that found these values, the size-18 lower bound and the open
programs are in [busy_beaver.md](busy_beaver.md).

## The statement

A program is a list of commands from `+ - > [ ]` with matched brackets, run from four zero
counters under the semantics of `src/C4.ml`. A step is one interpreter transition, so a `]` that
jumps back costs a step and the `[` it lands on costs another. From
[`lean/C4/BusyBeaver.lean`](../lean/C4/BusyBeaver.lean):

```lean
def BBUpper (n B : Nat) : Prop :=
  ∀ p : List Cmd, p.length = n → (∀ x ∈ p, x ∈ Cmd5) → Balanced p → ∀ k, HaltsAt p k → k ≤ B

def IsBB (n B : Nat) : Prop :=
  BBUpper n B ∧ ∃ p : List Cmd, p.length = n ∧ (∀ x ∈ p, x ∈ Cmd5) ∧ Balanced p ∧ HaltsAt p B
```

`HaltsAt p k` says the run of `p` halts after exactly `k` steps and not before. So `IsBB n B`
says that no halting program of size `n` takes more than `B` steps, and that one takes exactly
`B`.

## The table

| n | BB(n) | program that takes BB(n) steps | programs of size n | theorem | file |
|---|---|---|---|---|---|
| 1 | 1 | `+` | 3 | `C4.bb1` | `Results.lean` |
| 2 | 2 | `++` | 10 | `C4.bb2` | `Results.lean` |
| 3 | 3 | `+++` | 36 | `C4.bb3` | `Results.lean` |
| 4 | 4 | `++++` | 137 | `C4.bb4` | `Results.lean` |
| 5 | 8 | `++[-]` | 543 | `C4.bb5` | `Results.lean` |
| 6 | 12 | `+++[-]` | 2,219 | `C4.bb6` | `Results.lean` |
| 7 | 16 | `++++[-]` | 9,285 | `C4.bb7` | `Results.lean` |
| 8 | 20 | `+++++[-]` | 39,587 | `C4.bb8` | `Results.lean` |
| 9 | 24 | `++++++[-]` | 171,369 | `C4.bb9` | `Results.lean` |
| 10 | 30 | `+++++[+--]` | 751,236 | `C4.bb10` | `Results.lean` |
| 11 | 36 | `++++++[+--]` | 3,328,218 | `C4.bb11` | `Results11.lean` |
| 12 | 42 | `+++++++[+--]` | 14,878,455 | `C4.bb12` | `Results12.lean` |
| 13 | 101 | `+[>++[->]+>>]` | 67,030,785 | `C4.bb13` | `Results13.lean` |
| 14 | 266 | `+[>++>+[->]>>]` | 304,036,170 | `C4.bb14` | `Results14.lean` |
| 15 | 279 | `+[>++>+[->]->>]` | 1,387,247,580 | `C4.bb15` | `Results15.lean` |
| 16 | 1,633 | `+[>++++>+[->]>>]` | 6,363,044,315 | `C4.bb16` | `Results16.lean` |
| 17 | 18,796 | `++>+[[->]>+++++>]` | 29,323,149,825 | `C4.bb17` | `Results17.lean` |

BB(18) is at least 433,988,378,195,796: `C4.bb18_lower` in `Lower.lean` proves that any `B`
with `IsBB 18 B` is at least that, because `++[>++[->+++>-]>>]` halts after exactly that many
steps. That run is far too long to simulate, so the proof jumps over the inner loop:

- Short runs between three points of the program (the outer `[`, the start of the inner loop
  body and the outer `]`) are proved with the counters as variables.
- Two passes of the inner loop `[->+++>-]` move the counters by a fixed amount, so by induction
  `m` double passes take `18 m` steps and move them by `m` times that amount.
- A small simulator strings these moves together, and each move is proved to agree with the
  real machine. Running it takes about 150 moves and gives the step count.

The exact value of BB(18) is open.

The files are in `lean/C4/`. Sizes 13 to 17 are split into chunk files in `lean/C4/BB13/` to
`lean/C4/BB17/` so that they build in parallel.

## Checking it

```sh
cd lean
lake build                              # every theorem in the table
taskset -c 0-7 nice -n 19 lake build    # the same on 8 cores, keeping the machine usable
```

Lean 4.36 with no other dependencies. On 8 cores, size 16 takes about 3 minutes and size 17
about 12. The smaller sizes take seconds. To see what a theorem rests on, add
`#print axioms C4.bb17` to a file that imports `C4`.

## How the proofs work

Sizes 1 to 13 check every balanced program of size `n`. Sizes 14 to 17 build on the value one
size smaller, through `bbUpper_of_checkNF` in `lean/C4/Check.lean`, and skip most programs with
these proved reductions:

- **Leading `-`, `>` or `[`.** On zero counters, a leading `-` or `>` changes nothing and a
  leading `[` skips to its matching `]`. Such a program runs one step longer than a smaller
  program (`lead_DN`, `lead_T`), so only programs starting with `+` are checked.
- **Trailing `+`, `-` or `>`.** The program halts at most one step after the program without
  its last command (`suffix_bound`), so it is covered by `BB(n - 1) + 1`. Only programs ending
  in `]` are checked.
- **Non-halting prefixes.** If a prefix never halts on its own, no program starting with it
  halts (`prefix_nonhalt`). This settles a whole subtree of programs at once.

Each program left over passes one of four checks. Each check has a soundness theorem:

1. **It halts within `B` steps.** The program is run until it stops.
2. **A shifted cycle shows it never halts** (`cycleOK_sound`). The run comes back to the same
   position with every counter equal or larger, and no counter that grew was tested at zero in
   between.
3. **Abstract interpretation shows it never halts** (`absOK_sound`). Counters are abstracted to
   `0…K` or "more than K", and a closed set of abstract states contains no halted state.
4. **An inductive certificate shows it never halts** (`checkCert_sound`). The certificate is a
   family of patterns at loop heads, with counters linear in parameters `x, y`. Each pattern
   reaches another one with the parameters mapped affinely, and a real run reaches one of them.
   The checker replays the run symbolically, jumping over loops that run `k(x, y)` times; that
   jump is proved by induction on the iteration count (`accel_sound`).

The cycles, abstract state sets and certificates are found by search code that is not
verified (`lean/C4/Finder.lean`, `findCycle`, `explore`). A bad search result makes a check
fail; it can't make a false theorem.

## What is trusted

- **Lean's compiler.** The per-program checks use `native_decide`, which runs them as compiled
  code and trusts the compiler as well as the kernel. `#print axioms C4.bb17` lists these next
  to `propext`, `Classical.choice` and `Quot.sound`. The soundness theorems themselves use only
  those three standard axioms.
- **The transcription of the interpreter.** `lean/C4/Semantics.lean` is copied by hand from
  `src/C4.ml`, line by line, with the same zipper, `seek` and handling of unmatched brackets.
  Nothing machine-checks that the two agree. As a test, the Lean step counts match an
  instrumented copy of the interpreter on every program in the table and on
  `+[>++[->+++>-]+>>]` (5,983,244 steps). The size-18 champion runs too long for that check.
