# Busy beavers for C4

This records what we computed about C4's busy beaver function, how the
non-halting proofs work, what is still open, and what was hard along the way.
BB(1) to BB(17) are proved in Lean (see [`lean/`](../lean/)). The size-18
lower bound and the open programs come from our own C and Python provers,
whose soundness is argued below but not machine-checked (see [Trust](#trust)).

## Definition

- A program is a string over `+ - > [ ]` (no I/O). Its size n is the number
  of commands.
- It starts with all four counters at 0 and runs under the semantics of
  `src/C4.ml`.
- A step is one interpreter transition. A `]` that jumps back costs one step,
  and the `[` it lands on runs again and costs another.
- BB(n) is the largest number of steps taken by a halting program of size n.
- Σ(n) is the largest value left in a single counter by a halting program of
  size n.

Two variants:

- **Balanced**: brackets must match. This is the main table.
- **All strings**: any string is allowed, because the interpreter accepts
  unmatched brackets.
  - An unmatched `]` on a nonzero counter rewinds the program to its first
    command: `seek` runs out of commands and hands back the whole program.
  - An unmatched `[` on zero skips to the end, which halts.

  So an unmatched `]` is a loop over everything before it that costs one
  character instead of two.

## Results

### Balanced programs

| n | programs | halt | never halt | open | BB(n) | champion | Σ(n) |
|---|---|---|---|---|---|---|---|
| 1 | 3 | 3 | 0 | 0 | 1 | `+` | 1 |
| 2 | 10 | 10 | 0 | 0 | 2 | `++` | 2 |
| 3 | 36 | 35 | 1 | 0 | 3 | `+++` | 3 |
| 4 | 137 | 130 | 7 | 0 | 4 | `++++` | 4 |
| 5 | 543 | 502 | 41 | 0 | 8 | `++[-]` | 5 |
| 6 | 2,219 | 2,007 | 212 | 0 | 12 | `+++[-]` | 6 |
| 7 | 9,285 | 8,232 | 1,053 | 0 | 16 | `++++[-]` | 7 |
| 8 | 39,587 | 34,492 | 5,095 | 0 | 20 | `+++++[-]` | 8 |
| 9 | 171,369 | 146,982 | 24,387 | 0 | 24 | `++++++[-]` | 9 |
| 10 | 751,236 | 635,250 | 115,986 | 0 | 30 | `+++++[+--]` | 10 |
| 11 | 3,328,218 | 2,778,016 | 550,202 | 0 | 36 | `++++++[+--]` | 11 |
| 12 | 14,878,455 | 12,271,433 | 2,607,022 | 0 | 42 | `+++++++[+--]` | 12 |
| 13 | 67,030,785 | 54,678,811 | 12,351,974 | 0 | 101 | `+[>++[->]+>>]` | 13 |
| 14 | 304,036,170 | 245,487,945 | 58,548,225 | 0 | 266 | `+[>++>+[->]>>]` | 14 |
| 15 | 1,387,247,580 | 1,109,518,888 | 277,728,692 | 0 | 279 | `+[>++>+[->]->>]` | 21 |
| 16 | 6,363,044,315 | 5,044,386,773 | 1,318,657,542 | 0 | 1,633 | `+[>++++>+[->]>>]` | 180 |
| 17 | 29,323,149,825 | 23,055,674,234 | 6,267,475,591 | 0 | 18,796 | `++>+[[->]>+++++>]` | 3,180 |
| 18 | 135,700,543,190 | 105,879,341,571 | 29,821,201,602 | 17 | ≥ 5,983,244 | `+[>++[->+++>-]+>>]` | ≥ 332,440 |

- **Sizes 1 to 17:** every program is classified, so these values are exact
  (subject to [Trust](#trust)).
- **Size 18:** 17 programs are still open, so the values are lower bounds.
- **Checked against the real interpreter:** every champion's step count was
  re-run with a copy of `src/C4.ml` instrumented to count transitions.
- **Σ champions:** the Σ(15) champion is `+>+[++++[>-]>>]`. Σ(16) is held by
  `++>+[[->]>++++>]` (1,460 steps). From size 17 on, the BB champion also
  holds Σ.

### All strings

| n | BB(n) | champion |
|---|---|---|
| 1 to 10 | same as balanced | |
| 11 | 60 | `>++[->]>>>]` |
| 12 | 108 | `++[->>>]++>]` |
| 13 | ≥ 231 | `+>]+++[->]>>]` |

At size 13, `+++[->>]>]+>]` is still open: the provers don't yet handle its
restart loop well (see [Problems we hit](#problems-we-hit)). Unmatched
brackets pay off from size 11, where the champion is 60 steps against 36.

## How it works

Every program goes through a pipeline. A program reaches a stage only if the
earlier stages left it undecided.

### 1. Exhaustive search in C (`bb3.c`)

- **Enumeration:** all programs of size n are generated with OpenMP (24
  threads). Size 18 has 1.4×10¹¹ programs and took 12 minutes.
- **Halting:** each program runs for up to 10⁴ steps, then 10⁶ for programs
  the deciders below leave undecided. A program that halts updates BB and Σ.
- **Repeated or shifted state (non-halting):** this check runs at every `[`.
  - **What's recorded:** the counters at the previous visit to the same
    (position, pointer), and at a Brent-style checkpoint (the 1st, 2nd, 4th,
    8th, … visit).
  - **The condition:** each counter is now equal or larger, and every counter
    that grew has not been seen as zero since that visit. A counter is "seen as
    zero" when `[` or `]` tests it at 0 or `-` hits it at 0.
  - **Why that's a proof:** the segment between the two visits replays
    exactly. Counters that grew pass every nonzero test again and never
    saturate, and the others behave identically. So it repeats forever.
- **Abstract interpretation (non-halting):**
  - **The model:** each counter is tracked as 0, 1, …, K or "more than K", and
    `-` on "more than K" may give either K or "more than K". This is an
    over-approximation: every real run is a path in the abstract graph.
  - **The search:** all reachable abstract states are explored, for K = 1, 2
    and 4.
  - **Why that's a proof:** if no reachable state is past the end, the program
    can't halt.
  - **What it catches:** most programs that end in `+]`, where a loop test
    right after an increment can never see zero.

### 2. Inductive provers in Python (`induct2.py`, `prover.py`, `multi.py`, `residues.py`)

What's left are bouncers: counters grow forever, but the loop structure
changes with their size, so no state ever repeats or simply shifts. The idea
is to guess a pattern from a concrete run and prove it by induction with
symbolic execution.

- **The pattern:** at a loop head (position, pointer), the counters are
  P(x) = a + b·x for a symbolic natural number x ≥ M0. For example,
  (x, 0, 2x+1, 0).
- **The proof:** run the program symbolically from P(x). Each counter is an
  affine expression in x.
  - **Branching:** a test is decided only if it has the same outcome for
    every x ≥ M0. Otherwise the attempt fails. Deciding a test adds
    constraints that raise M0.
  - **Acceleration:** inner loops whose iteration count depends on x are
    jumped over in closed form. One super-iteration of the loop (1 to 4
    passes back to its head with the same pointer) is executed plainly as a
    template. If it changes the counters by a constant vector D, and every
    zero-sensitive test in it keeps its outcome while its counter stays
    positive, the loop runs exactly k such super-iterations. The number k is
    computed exactly as a minimum of affine floors, which requires the
    divisions to be exact. The counters then jump to r0 + k·D. Template
    passes may not accelerate inner loops themselves, so the "same path
    every iteration" argument stays sound.
- **The conclusion:** if the run returns to the same head with counters
  P(g(x)), where g(x) = c + e·x and g maps [M0, ∞) into itself, then by
  induction it returns infinitely often. A concrete run that reaches P(x0)
  with x0 ≥ M0 then proves the program never halts.
- **Choosing the pattern:** a and b come from pairs of concrete visits.
  The guesser tries:
  - **Step scalings:** for example 2x+1 instead of x, so that halving stays
    exact.
  - **Phase starts:** visits where the pointer has just changed. This catches
    programs that run a "phase loop" many times between pattern repeats.
  - **Strides:** using every 2nd, 3rd or 4th visit.

Three generalizations were needed:

- **`multi.py`, several parameters:** counters affine in (x, y) or (x, y, z)
  on a box x ≥ X0, y ≥ Y0. This proves Pell-like programs such as
  `+[->++[>++>>]>-]`, whose phase values 17, 41, 99, 239, 577, … follow
  x(n+1) = 2x(n) + x(n−1). The map is (x, y) → (29x + 12y + 8, 12x + 5y + 4).
  Components that are affine in another one, such as a counter that always
  equals x − 1, are tied to it rather than given their own parameter.
- **`residues.py`, residue classes:** see
  [Collatz-like programs](#collatz-like-programs).
- **Restart loops:** an unmatched `]` jumps to position 0, so position 0 is
  treated as a loop head. This is still incomplete.

### Trust

Running a program longer never proves it doesn't halt. The trust comes from
the soundness arguments above, so these checks are sanity checks, not
evidence of non-halting:

- **Interpreter agreement:** the C and Python simulators agree with the
  instrumented interpreter on about 3,600 random halting programs, both
  balanced and unbalanced.
- **C deciders:** every program they classified as non-halting up to size 12
  ran 10⁶ steps without halting.
- **Negative controls:** run on about 4,200 halting programs of size 16 and
  on the champions, with the concrete run cut off before they halt, the
  provers produced no proof. A proof of a program that halts would mean a
  soundness bug.
- **Proved holdouts:** every proved holdout of sizes 16 and 17 still ran
  after 3×10⁸ steps.

**Lean.** Sizes 1 to 17 are machine-checked (`lean/`):

- **Semantics:** C4's semantics are transcribed from `src/C4.ml`.
- **Enumeration:** a generator of every balanced program is proved complete.
- **Checks:** each program is either run to its halt, or proved non-halting
  in one of two ways, each with a proved checker:
  - **abstract interpretation:** counters tracked as 0 to K, or "more than K";
  - **inductive certificates:** the method above, rebuilt in Lean. The
    patterns can have two parameters or come in residue-class families, and
    loop acceleration is proved by induction on the iteration count.
- **What's trusted:** the certificates come from an unverified Lean port of
  the finder; only the checkers are trusted. The per-program checks run as
  compiled code (`native_decide`, which trusts Lean's compiler), and the
  transcription of the interpreter isn't machine-checked.

Proved reductions skip most programs:

- **Non-halting prefixes:** a prefix that never halts settles every program
  starting with it.
- **Trailing `+`, `-` or `>`:** the program is covered by the value one size
  smaller.
- **Leading `-`, `>` or `[`:** the program runs one step longer than a smaller
  program, so only programs starting with `+` are checked.

A shifted-cycle checker settles most non-halting programs cheaply. Size 17
takes about 12 minutes on 8 cores.

## Collatz-like programs

The Collatz problem asks whether repeatedly applying n → n/2 (n even) or
n → 3n+1 (n odd) always reaches 1. Nobody can prove it. Conway showed that
the general version, with rules chosen by residues mod m, is undecidable.
Counter machines implement such rules naturally: a loop that subtracts 3 at
a time leaves x mod 3 behind, and the rest of the program branches on it.

We call a program Collatz-like when the counters at the start of each round
follow a rule that depends on residues. Small C4 programs reach this quickly:

- **Size 17:** `+[[>+++[->]>-]>>]` and `+[[>++>[->]>-]>>]` (proved
  non-halting).
  - Their round values are 14, 220, 3,511, 56,174, 898,780, …, so
    x → 16x − c, where the correction c is chosen by x mod 3.
  - Here the residue sequence is a fixed cycle (1 → 2 → 2 → 1), so a closed
    set of three patterns 3y + c proves it. Each pattern maps into the set
    with y growing.
- **The size-18 champion** `+[>++[->+++>-]+>>]` halts after 5,983,244 steps.
  - Each round multiplies a counter by about 3/2: 1, 10, 16, 25, 40, 64, 97,
    145, 220, 334, 502, …, 221,623. The small corrections depend on residues,
    and the run stops when one of them fails.
  - That's the shape of bbchallenge's "Hydra", a 3/2 map whose halting is an
    open problem.
  - The plain search missed it, because it runs longer than 10⁶ steps. It
    turned up only when the holdouts ran for 5×10⁹ steps.
- **Its sibling** `++[>++[->+++>-]>>]` is one of the 17 open programs. It
  follows the same 3/2 rule and hasn't halted after 5×10⁹ steps. Proving it
  never halts, or finding where it does, may be as hard as Hydra.

## Open programs (size 18)

All 17 ran for 5×10⁹ steps without halting. They are grouped by how much
the largest counter grows from one round to the next.

| growth per round | programs |
|---|---|
| ×1.5 (3/2 map, Hydra-like) | `++[>++[->+++>-]>>]` |
| ×1.618 (golden ratio, Fibonacci-like) | `+[>++[>+>++>--]>-]` |
| ×2 | `+>+[+++>[->++>]>>]`, `+[+>>>++[->++>]>>]` |
| ×3 | `+[[>++++[->]>-]>>]`, `+[[>+++>[->]>-]>>]`, `+[>>>++[->+++>]>>]` |
| ×5 | `+[>++[->+++++>]>>]` |
| alternating ×1.5 and ×0.67 (slow growth) | `+>+[++>[->++>-]>>]`, `+[>>>++[->++>-]>>]`, `+[>+>>[->++>-]>+>]` |
| about ×1 (additive growth) | `+[+>++++[->>-]>+>]`, `+[+>+++>>[->>-]>>]`, `+[++>+++++[->>]>>]`, `+[++[+>]++[->]>>-]`, `+[++[+>]+>[->]>>-]`, `++[[-[->+>]>>]++>]` |

Most look like they need a larger residue modulus, more parameters, or more
patterns, rather than new ideas. The 3/2 map is the exception.

## Observations

- **Small sizes:** up to size 12, the best a program can do is a single loop
  that wastes steps, like `+++++[+--]` (one `+` and two `-` per pass). Real
  structure starts at size 13: a loop with a rotating inner scan `[->]`.
- **Growth:** BB rises slowly to size 15 (279), then jumps: 1,633, 18,796 and
  at least 5,983,244. That's the same early explosion as Turing-machine busy
  beavers, where 4 states give 107 steps and 5 give 47,176,870.
- **Rotation:** `>` only rotates forward, so a loop body whose net rotation
  isn't a multiple of 4 tests a different counter on each pass. Almost every
  champion and holdout depends on that.
- **First non-halting program:** `+[]` at size 3 (balanced). With unmatched
  brackets it's `+]` at size 2.
- **Prior work:** nobody seems to have done this for a C4-like model.
  bbchallenge has related tables for register machines, Brainfuck (with
  8-bit cells, so not comparable), FRACTRAN and "CounterScript".

## Problems we hit

- **Last visit only:** comparing each loop-head visit only with the previous
  one missed simple cycles of period 4, like `++[>+++[->]+>>]`. Adding Brent
  checkpoints fixed that.
- **Step scaling:** the first one-parameter prover normalised the pattern
  step to its smallest form. Programs that halve counters need P(x) = 2x + 1,
  so the guesser now tries several scalings.
- **Phase loops with period 2:** some phase loops only repeat every second
  pass, so acceleration now tries 1 to 4 passes per super-iteration.
- **Too few samples:** exponential programs give few pattern samples
  (17, 577, 19,601, …), so the multi-parameter prover had to work from three.
- **Unmatched brackets:** the interpreter allows them, and this changes the
  answer, so it needed its own enumeration and semantics. We checked it
  against the interpreter.
- **Slowness:** the Python provers sometimes spend a long time on hopeless
  candidates, because every failed attempt uses up its symbolic step budget.
  Per-program timeouts fixed the size-18 run; a smaller budget would be
  better.
- **The 10⁶ cut-off:** the plain search's limit hid the size-18 champion.
  Every holdout that no prover settles should be run much longer before
  calling a value exact.

## Open questions

- **Exact BB(18):** settle the 17 open programs. Most need stronger
  guessers; the 3/2 map may be a real "cryptid".
- **Formal certificates:** certify the deciders' results in Lean.
- **All-strings variant:** finish size 13 and go further. Restart loops make
  this variant stronger.
- **Smallest cryptid:** find the smallest C4 program that encodes a known
  open problem, such as Hydra or the 5n+1 problem.
- **Comparisons:** compute BB for other counter-machine models, such as
  Brainfuck with unbounded cells and a saturating `-`.

## Files

The search code is in the session scratchpad (`bb/`), not in the repository:

- `bb3.c`, `bb4.c`: balanced search, with verification and dump modes.
- `bbu.c`: all-strings search (run with `ALL=1`).
- `trace.py`, `induct2.py`, `prover.py`, `multi.py`, `residues.py`: provers.
- `drive.py`, `drive2.py`, `negctl.py`: drivers and negative controls.
- `hold_*.txt`, `open_18.txt`: holdouts and open programs.
