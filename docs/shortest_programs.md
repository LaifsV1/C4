# Shortest programs

For a few simple functions, this lists the shortest C4 programs that compute
them, found by exhaustive search.

## Setting

- The input x starts in r1 (and y in r2 for functions of two numbers), with
  the other counters at 0 and the pointer on r1.
- The program may leave its answer in any one counter, the same one for every
  input. The other counters may hold leftovers.
- Programs use `+ - > [ ]` with matched brackets.

## Results

| computes | program | size | answer in |
|---|---|---|---|
| 1 if x ≠ 0, else 0 | `[>]+` | 4 | r2 |
| 1 if x = 0, else 0 | `[>]>+` | 5 | r2 |
| x + y | `[->+>>>]` | 8 | r2 |
| 2x | `[->++>>>]` | 9 | r2 |
| x − y, or 0 if y > x | `+[[->]>>]` | 9 | r1 |
| 3x | `[->+++>>>]` | 10 | r2 |
| x div 2 | `-[-->+>>>]` | 10 | r2 |
| x mod 2 | `[[->>]+>>]` | 10 | r3 |

Each program was checked on x up to 300 (x and y up to 40 for two inputs),
and every shorter program fails on a small input (see Method). Some of them
rely on rotation. For example, `[>]+` puts 1 in r2 only when x ≠ 0: the loop
moves the pointer to the empty r2 and stops there, while for x = 0 the loop
is skipped and the `+` lands on r1.

## Method

Every balanced program up to size 13 was run on the inputs 0 to 9 (pairs from
0 to 4 for two inputs). A program is ruled out for a function when either:

- for every counter, some input makes it halt with a wrong value in that
  counter, or
- on some input it provably never halts. Two checks prove this:
  - **Shifted cycle.** The run returns to the same `[` with the pointer on the
    same counter, every counter equal or larger, and no counter that grew was
    tested at 0 in between. The same stretch then repeats forever.
  - **`+]`.** A `]` right after a `+` always jumps back, and the loop's body
    can only leave through that `]`, so the program never halts once it gets
    there.

Programs that hit the step limit (3,000) without being ruled out are
undecided. For every function in the table, every shorter program is ruled
out, with none undecided, so the programs in the table are the shortest.

## Not settled

- **x div 3:** `--[--->+>>>]` (12 commands) is the shortest found. Three
  programs of size 11 are right on inputs 0 to 2 and then keep running:
  `[-[>+>+>]>]`, `[-[>]>+>+>]` and `[-[>]>>++>]`. They almost certainly
  never halt on 3, but that isn't proved.
- **x mod 3, x², 2ˣ, x(x+1)/2, x·y, min(x, y) and max(x, y):** no program of
  up to 13 commands was found, but some runs of that size were too long to
  settle.

The search was a short C program that is not in the repository. Sizes up to
13 take about 40 seconds on one core.
