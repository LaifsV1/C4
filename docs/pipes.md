# Pipes of C4 programs

Several programs in this repository are pipes of C4 programs (the 3D maze
and shooter, the Mandelbrot and Julia sets, Rule 110). This document asks
what a pipe can compute that a single program can't. In short:

- one program remembers only about 3·log T bits of what it has read, so
  palindromes take it exponential time;
- a fixed pipe of k programs only divides that exponent by about k;
- a pipe whose length grows with the input escapes the bound: n/2 copies of
  a small "peel" program decide palindromes in quadratic time.

The `peel.c4` and `verdict.c4` programs used below are not in the
repository yet.

Summary:

| Result | Status |
|---|---|
| Counting bound for one filter | True. At a read only 3 counters matter, so there are ≤ r·(T+258)^3 cut states (r = number of `,`). Sorting lines is hard; sorting bytes is not. |
| Fusion of a fixed pipe | True. The cut state of a k-stage pipe is k configurations, with nothing in the pipe buffers. A fixed pipe is simulated in time O(T^{4k+2}) by one 3-counter machine with free finite control (FMR style), so it gives at most a polynomial speedup over counter machines. That is a separate simulation theorem, not a consequence of the counting bound. For one C4 filter it is conjectured: C4's structured loops need one more register than is available for the digit dispatch in the construction given here. |
| Length is memory | True. ⌊n/2⌋ copies of `peel.c4` plus `verdict.c4` decide palindromes in O(n²) total steps (measured). With k stages and programs of polynomial size, the time is at least 2^{Ω(n/k)} (proved). The matching 2^{O(n/k)} upper bound via block peels relies on the Theorem 3 simulation. |
| Degree hierarchy | True as a lower bound, with a gap in the constants. "k counts equal" (L_k) is linear with k−1 stages; s stages need time Ω((n/k)^{(k−1)/(3s)}), so one filter needs n^{Ω(k)}, and linear time needs at least (k−1)/3 stages. It is essentially Fischer–Meyer–Rosenberg's counter hierarchy with "stages" in place of "counters". The upper bounds for fewer stages rely on the Theorem 3 simulation. An infinite hierarchy needs multi-byte kinds, because one byte gives at most 256 kinds. |

## 0. Model

A C4 program P is a word over `+-><[].,`. A *configuration* is
(r1, r2, r3, r4, pc), where pc ∈ {0, …, |P|} (|P| = halted). In
`src/C4.ml` the registers rotate on `>`, so the current register is
always r1 and nothing else needs recording. A *step* is one call of
`transition`. Writing the bytes of the input x followed by EOF, P
defines a function F_P(x) = the bytes it writes; F_P is total when P
halts on every input.

Two facts are used throughout:

* (F1) After t steps every counter is ≤ 256 + t ≤ 257 + t. Only `,`
  (which sets a value ≤ 256, or 0 at EOF) and `+` (one per step)
  increase a counter. The looser 257 + t is used below.
* (F2) At a `,` the current register is overwritten. So the future
  behaviour from a configuration about to execute `,` depends only on
  (pc, r2, r3, r4) and on the rest of the input.

For a pipe P1 | … | Pk, the step count of a real Unix run depends on
timing. For example, in `+[.]` piped into a program that reads one
byte and halts, the first stage fills the OCaml and kernel buffers
before SIGPIPE arrives. So the *time* T of a pipe is defined as the
total number of steps in the demand-driven schedule of §2, and T_j is
stage j's share there. Lemma 2(2) shows that this is at most the step
count of every real run, so lower bounds on T are lower bounds for
real pipes.

## 1. Counting bound for one filter

**Lemma 1 (cut lemma).** Let P have r reads (`,` symbols). Fix a set X
of input prefixes and suppose that every x ∈ X has at least one
extension xy_x on which P runs at most T steps. Define σ(x) = (configuration when P first
executes its (|x|+1)-th read, output written so far), or (halted,
output) if P halts before that read. Then:

1. F_P(xy) is determined by σ(x) and y.
2. Among x ∈ X, the configuration part of σ(x) takes at most
   r·(T+258)^3 values, ignoring r1.

*Proof.* Up to the (|x|+1)-th read, P has only seen the bytes of x, so
everything up to that moment, including the output so far, depends on
x alone. In particular, the steps taken before the cut are the same on
every extension, so on xy_x there are at most T of them. After that moment the run depends only on the configuration
and on y, and by (F2) not on r1. The configuration has pc at one of r
reads, and by (F1) each of r2, r3 and r4 has one of at most T+258
values (0 … T+257). ∎

**Theorem 1 (counting bound).** Suppose P decides a language L: it
writes `yes\n` or `no\n`, and nothing else. Let X be a set of prefixes
in which every x has an extension in L and an extension outside L,
and in which any two distinct x, x′ ∈ X have a y with exactly one of
xy, x′y in L, where xy has length n. If P runs in time T on all
inputs of length n, then
|X| ≤ r·(T+258)^3.

*Proof.* For x ∈ X, the output so far is a prefix of both `yes\n` and
`no\n`, so it is empty. P has not halted before the cut, because then
its output would be fixed by x alone. So σ(x) is just the
configuration. If σ(x) = σ(x′), then F_P(xy) = F_P(x′y) for every y, a
contradiction. Lemma 1 then bounds the number of values. ∎

So log₂|X| ≤ log₂ r + 3·log₂(T+258): at most 3·log T + O(1) bits cross
any cut. This is exactly the one-message (one-way) communication
complexity argument (fooling sets: Kushilevitz–Nisan 1997, ch. 1, 4).
For counter machines it is Fischer–Meyer–Rosenberg 1968, Thm 1.3(a),
which proves T ≥ 2^{n/2k} for {x a x^R} on one-way k-counter machines.

**Corollaries** (Σ = an alphabet of s ≥ 2 bytes other than the
terminators 0–10; n = input length):

* *Palindromes* of length n = 2m. Take X = Σ^m; x and x′ ≠ x are
  separated by y = x^R. So s^m ≤ r·(T+258)^3, and
  T ≥ (s^{n/2}/r)^{1/3} − 258 = 2^{Ω(n)}.
* *Equal halves* {u#u}: the same argument with y = #x.
* *Reversal* (output x^R): this is a function, so use Lemma 1
  directly. For x ∈ Σ^m and y ∈ Σ^m, the output written before the cut
  is a common prefix of y^R x^R over all y, which is empty. So σ(x)
  determines x, and again T = 2^{Ω(n)}.
* *Sorting lines*: m distinct lines, each a word of length
  ℓ = 2⌈log₂ m⌉ over {a, b} that is not all-a. Take X = such multisets.
  - The output written before the cut is a common prefix of sorted(x)
    and of sorted(x + one more line a^ℓ). So it is a^j for some
    j ≤ ℓ: it is not empty, but it takes at most ℓ+1 values.
  - The sorted output determines the multiset.
  - So (m/2)^m ≤ C(2^ℓ−1, m) ≤ (ℓ+1)·r·(T+258)^3, which gives
    T ≥ 2^{Ω(m log m)} = 2^{Ω(n)}, since n = Θ(m log m).
* *Sorting bytes is not hard*: a byte string has only C(m+255, 255) ≤
  (m+1)^{255} distinct multisets of a length-m prefix. The bound gives
  only polynomial time, and counting sort shows the information really
  is that small. Sorting is hard only for records such as lines.

`palindrome.c4` takes about 257^n steps, while the bound is about
s^{n/6}. The gap is in the base of the exponent, not in its form.

## 2. Fusion: a fixed pipe is one machine with 4k counters

**Kahn semantics.** Each stage reads one channel and writes one,
reads block, and the stage is deterministic. So each stage computes a
monotone stream function, and the pipe's output is the composition
F_{Pk} ∘ … ∘ F_{P1}, whatever the timing (Kahn 1974). Timing does not
matter: kernel buffer sizes, the interpreter flushing stdout before
each `,` and at exit, or a stage blocking on a full pipe. Two Unix
details also fit:

* When a stage halts, its reader sees EOF, and `,` after EOF keeps
  returning 0 (as `read_nat` does).
* A stage that writes after its reader has exited is killed by SIGPIPE.
  Its unread output never matters.

**Demand-driven schedule** (Kahn–MacQueen 1977, coroutines). Run stage
k. When stage j executes `,`, suspend it and run stage j−1 until it
writes one byte (hand that byte to j) or halts (hand j an EOF, now and
forever). Stage 1 reads the real input.

**Lemma 2.** In the demand-driven schedule:

1. The output is the pipe's output, byte for byte. Just before stage 1
   reads input byte i, the output equals the Kahn-semantics output of
   the pipe on the first i−1 bytes with no EOF. This is the operational
   notion: a program that reads before writing a constant has written
   nothing yet, even though every completion starts with that constant.
   So interactive pipes such as `raycaster` produce the same bytes
   between the same keystrokes. There are two caveats for real
   terminals:
   - A stage that writes and then computes for a long time without
     reading keeps its bytes in the OCaml buffer, so they appear later,
     but in the same order.
   - EOF from a terminal (Ctrl-D) is not sticky: OCaml reads again. So
     "EOF forever" holds for pipe and file input only.
2. Each stage's run is a prefix of its run in the real pipe, so its
   steps are ≤ T_j.
3. When stage 1 is about to read input byte i, every stage is suspended
   at a `,` and no byte is in transit.

*Proof.* (3) Stage 1 runs only on behalf of stage 2, which is
suspended at a `,`; that stage runs only on behalf of stage 3, and so
on. Bytes are handed over one at a time and consumed at once.

(2) Stage j is run only until it writes a byte that stage j+1 then
consumes, or until it halts after stage j+1 asked for more. In the real
run stage j+1 consumed the same bytes (determinism, by induction from
stage k down), so stage j got at least that far.

(1) Same output by Kahn determinacy. At the moment in (3), stage k is
blocked on a read that cannot be served without byte i, since every
stage below it is in the same position. So no stage can make progress
on the first i−1 bytes, and the output so far is the Kahn output of
that partial stream. ∎

If stage 1 is never asked for byte i, because some stage halted or the
last stage stopped reading, then the pipe's output is fixed by the
first i−1 bytes. For a prefix in a fooling set this is impossible,
just as halting before the cut was in Theorem 1.

**Theorem 2 (cut bound for fixed pipes).** If a pipe P1 | … | Pk
decides L in time T, then for every fooling set X as in Theorem 1,

  log₂|X| ≤ Σ_j [ log₂ r_j + 3·log₂(T_j + 258) ] ≤ Σ_j log₂ r_j + 3k·log₂(T+258).

*Proof.* Use Lemma 2(3). At the cut, the state of the whole system is
the k configurations, each at a read, so r1 is irrelevant by (F2),
together with the output so far, which is empty for x ∈ X. If stage 1
is never asked for byte |x|+1, the output is fixed by x, which is
impossible for x ∈ X (see the remark after Lemma 2). The
counters of stage j are ≤ 257 + T_j by (F1) and Lemma 2(2). Then
finish as in Theorem 1. ∎

For example, palindromes need T ≥ (s^{n/2}/Π r_j)^{1/(3k)} − 258 =
2^{Ω(n/k)}. A fixed pipe still needs exponential time, and only the
constant in the exponent gets divided by k.

**Theorem 3 (a fixed pipe gives at most a polynomial speedup).** For
every pipe P1 | … | Pk there is a one-way counter machine M′ in the
Fischer–Meyer–Rosenberg (FMR) model, with 3 counters, a finite
control with arbitrary jumps, input by polling, and output, such that:

* M′ computes F_{Pk} ∘ … ∘ F_{P1};
* M′ runs in at most c_P·(T+258)^{4k+2} steps on every input on which
  the pipe takes T steps.

*Proof.*

1. Lemma 2 gives a one-way machine M with a finite control (the k
   program counters plus "which stage is running"), 4k counters, input
   by polling and output, running ≤ T steps with counters ≤ T+257.
2. As in FMR 1968, Thm 4.3(a), M is simulated by a one-tape Turing
   machine N with one track per counter in binary:
   - tape alphabet size g = 2^{4k}+2 (a bit per track, plus blank and
     marker);
   - tape length ≤ log₂(T+258) + O(1);
   - O(log T) steps of N per step of M (carries plus the zero test by a
     scan).
3. N is simulated by three counters, as in FMR Thm 3.1 (after P. C.
   Fischer 1966):
   - The two halves of the tape are base-(g+1) numbers in counters A
     and B, and C is scratch.
   - A head move is a divide with remainder (the remainder goes into
     the finite control) and a multiply-add.
   - Each move costs O(A + B) = O((g+1)^{log₂(T+258)+O(1)}) =
     O((T+258)^{4k+δ}) steps, where δ = log₂(1 + 3·2^{−4k}) ≤ 0.25.
4. Total: T·O(log T) steps of N, each costing O((T+258)^{4k+δ}), which
   is ≤ c_P·(T+258)^{4k+2}. ∎

**For one C4 filter this is not fully proved.** C4 has only structured
loops, so a remainder cannot be "kept in the finite control" across a
`]`. Dispatching on a popped digit needs the digit in a register,
together with a flag for the switch idiom. While B, the quotient, the
digit and the flag are all live, that is five values, one more than C4
has.

* `palindrome.c4` shows that four registers suffice to move a base-257
  digit from one stack to the other.
* It never dispatches on the digit, so it does not settle the five-value
  problem.

What is proved:

* a 5-register structured machine with I/O is enough;
* for C4 proper, a 4-register construction (perhaps using `>`-alignment
  tricks, as `palindrome.c4` does) is likely but not written out.

So "a fixed pipe of C4 filters is no more than polynomially faster than
a single C4 filter" is **proved for counter machines and conjectured
for C4 itself**. The speedup claim needs a simulation theorem of its
own; the counting bound alone does not give it. Minsky's prime-power
encoding would be exponential. The simulation is polynomial because of
the bounded counters (F1) and the binary tape.

The upper bounds in §3 (block peel) and §4 (b, c) use the same
simulation, so they carry the same caveat.

## 3. Length is memory

When the number of stages may grow with n, the cut bound
Σ_j(log r_j + 3 log T_j) is no restriction. A pipe of n/2 small stages
carries Θ(n log T) bits across a cut, because each stage holds a
character in a counter.

### The peel stage (a real C4 program)

`peel.c4` (1,445 commands, 4 reads) reads one line, ended by any byte
≤ 10 or EOF, as `palindrome.c4` does. It writes:

* the line itself, if its length is ≤ 1;
* the inner part c2…c_{m−1}, if c1 = cm;
* otherwise the inner part followed by the two bytes 0xFE 0xFF;

and then `\n`. It is streaming. It keeps K−c1, the previous byte and
the new byte in three counters (one scratch). It writes each byte one
step late, so it knows which byte was last. At the end it tests
c1 = cm by computing |(K−c1)+cm−K| with saturating subtraction, with
no branching on the bytes.

**Lemma 3.** Call a line *good* if 0xFF occurs in it at most as its
last byte. For a good line L, peel(L) is good, and peel(L) is a
palindrome iff L is.

*Proof.*

* If |L| ≤ 1, the line is unchanged.
* If c1 = cm (with |L| ≥ 2), then c1 ≠ 0xFF, since 0xFF can only be
  last and the line has length ≥ 2. So L is a palindrome iff its inner
  part is, and the inner part has no 0xFF at all.
* Otherwise L is not a palindrome. The output w·FE·FF ends in FF, and
  its first byte (w's first, or FE) is not FF. Here w is the inner part
  c2…c_{m−1}, which excludes L's last byte, so it contains no FF. So the output is not a
  palindrome and is good. ∎

So for every k, `peel^k | palindrome.c4` is correct on lines over
bytes 11…254, and the tail sees a palindrome-equivalent line. For a
palindrome that line has length n−2k.

`verdict.c4` (695 commands) prints `yes` iff its line has ≤ 1 byte.
After ⌊n/2⌋ peels, a palindrome has ≤ 1 byte left. A non-palindrome
became non-palindromic and good at its first mismatch, and good
non-palindromes have length ≥ 2, so they stay at length ≥ 2. Hence
`peel^{⌊n/2⌋} | verdict` decides palindromes. Each stage takes O(n)
steps, at most ~1,000 per byte (the byte moves are loops of ≤ 256), so
the total is O(n²).

### Tests

* `peel.c4` matched a Python reference on all 8,190 lines of length
  ≤ 5 over {a, b, c, 0xFE}, plain and with an FE FF tail, each with no
  terminator, `\n` and `\nzz`.
* Lemma 3 was checked by brute force on lines of length ≤ 6.
* `peel^{⌊n/2⌋} | verdict` was right on all 3,280 strings of length
  ≤ 7 over {a, b, c}.
* `peel^k | palindrome.c4` was right on all 114 cases over {a, b} with
  n ≤ 6 and every k whose tail line has ≤ 2 bytes.

### Measurements

Steps are counted by an instrumented copy of `src/C4.ml` (one step per
`transition`). `palindrome.c4` takes 2,153 / 9,002 / 1,158,599 steps for lines of
length 0/1/2 with a newline. All runs used `taskset -c 0 nice -n 19` (one core).

`palindrome.c4` (one filter):

| line | steps | time |
|---|---:|---:|
| (empty) | 2,153 | 0.00 s |
| a | 9,002 | 0.00 s |
| aa | 1,158,599 | 0.02 s |
| aba | 242,223,968 | 3.35 s |
| 4 chars | ≈ 6·10^10 (extrapolated ×257; README: 14 min) | |
| 6 chars | ≈ 4·10^15 (extrapolated; README: about 2 years) | |

`peel^{⌊n/2⌋} | verdict` (random palindromes over 10 letters, and two
non-palindromes: one with a mismatch next to the middle, one with a
mismatch at the ends):

| n | stages | palindrome: total steps | max per stage | mid mismatch | end mismatch | wall |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 7,874 | 6,424 | 9,669 | 10,138 | 0.01 s |
| 3 | 2 | 9,494 | 7,696 | – | 11,089 | 0.01 s |
| 4 | 3 | 16,417 | 8,511 | 17,964 | 28,592 | 0.01 s |
| 8 | 5 | 40,483 | 12,941 | 41,449 | 84,296 | 0.01 s |
| 16 | 9 | 113,693 | 21,495 | 113,465 | 227,921 | 0.02 s |
| 32 | 17 | 357,479 | 38,079 | 356,662 | 844,639 | 0.03 s |
| 64 | 33 | 1,278,009 | 73,231 | 1,271,891 | 3,245,187 | 0.06 s |
| 128 | 65 | 4,772,407 | 142,349 | 4,757,486 | 12,640,522 | 0.14 s |

Doubling n multiplies the total by about 3.7, which is quadratic. At
n = 3, the pipe takes 9,494 steps where `palindrome.c4` takes 242
million. A 128-character palindrome takes 0.14 s; `palindrome.c4` would
need about 257^128 ≈ 10^308 steps.

Where an early mismatch happens, the line keeps its length (the FE FF
tail replaces the two peeled bytes), so later stages cost a little
more. That only matters for the `palindrome.c4` tail below.

Trade-off: k peels in front of `palindrome.c4`:

| input | peels | tail line | peel steps | palindrome.c4 steps | wall |
|---|---:|---:|---:|---:|---:|
| abccba | 2 | 2 | 19,012 | 1,182,183 | 0.02 s |
| abccba | 3 | 0 | 25,436 | 2,153 | 0.01 s |
| abcdcba | 2 | 3 | 21,118 | 247,167,058 | 3.36 s |
| abcdcba | 3 | 1 | 28,586 | 9,212 | 0.01 s |

Each peel stage divides the tail's work by about 257² for 2·O(n)
extra steps. Note that for a non-palindrome whose mismatch is at the
ends, the tail line stays long (`abccbx` with 2 peels gives a 6-byte
tail, which did not finish in 120 s). So `peel^k | palindrome.c4` is
always correct, but only fast when the tail line is short. The
`verdict` tail has no such problem.

### The trade-off with k stages

**Theorem 4.** For palindromes of length n over s ≥ 2 letters, any
pipe of k stages, each with at most p reads, needs total time
T ≥ s^{n/(6k)}/p^{1/3} − 258. Conversely, for each k ≥ 2 there is a
pipe of k stages with programs of size O(n/k) that decides palindromes
in time n^{O(1)}·2^{O(n/k)}, via the simulation of Theorem 3 (proved
for counter machines, conjectured for C4). For k = 1, `palindrome.c4`
gives 2^{O(n)}.

*Proof.*

* Lower bound: Theorem 2 with X = Σ^{n/2}.
* Upper bound: use k−1 "block peels" with b = ⌈n/(2(k−1))⌉ and the
  `verdict` tail.
  - A block peel is `peel` with b characters at each end. It stores the
    first b bytes and a sliding window of the last b bytes. On a
    mismatch it appends FE FF.
  - It is a one-way Turing machine with 2b + O(1) cells over the byte
    alphabet and O(b) steps per input byte.
  - Simulating that machine as in step 3 of Theorem 3 costs
    O(259^{2b+O(1)}) per step.
  - The machine can write the constant b itself, so the program has
    size O(b). Alternatively, b can be read from a header.
  - Lemma 3 holds for block peels with the same proof. ∎

The program size must be bounded. Without a bound, one filter that is
a nested-switch decision tree of size about 256^{n/2} decides length-n
palindromes in O(n) steps, and the p^{1/3} factor absorbs everything.
Under the assumption p ≤ poly(n), the p^{1/3} factor is only
polynomial. Then for this problem the optimal time is 2^{Θ(n/k)} up to
polynomial factors: polynomial time needs k = Ω(n/log n) stages, and
b = log n gives n^{O(1)} with k = O(n/log n).

The block peel is analysed here, not built and measured. The
single-character peel (b = 1) is the measured case.

## 4. The degree hierarchy

Let L_k = { w ∈ {a1,…,ak}* : #a1(w) = … = #ak(w) }.

**Theorem 5 (lower bound).** A pipe of s stages, each with at most p
reads, that decides L_k in time T on inputs of length n = k·m satisfies

  (m+1)^{k−1} ≤ p^s·(T+258)^{3s},  so  T ≥ (m+1)^{(k−1)/(3s)}/p^{1/3} − 258.

In particular one filter (s = 1) needs n^{(k−1)/3}/O_k(1), which is
n^{Ω(k)}. Linear time needs s ≥ (k−1)/3 stages.

*Proof.* X = { a1^m a2^{c2} … ak^{ck} : 0 ≤ ci ≤ m } has (m+1)^{k−1}
elements. Each has an extension of length n = km in L_k (pad every
letter up to m), on which the time bound applies. Each also has an
extension outside L_k (add one more a1); its length does not matter,
because Lemma 1 needs the time bound only on one extension. Two different elements have
different count vectors, and the padding that balances one unbalances
the other. Apply Theorem 2. This prefix set is Fischer–Meyer–Rosenberg's
(Thm 3.3(b), 4.3(b)), with their r counters replaced by 3s live
counters. ∎

**Upper bounds.**

* (a) With k−1 stages, described but not built:
  - Stage i copies its input byte by byte (`.` does not destroy the
    register, so it classifies each byte after writing it).
  - It keeps #a_i − #a_{i+1} as a pair of counters, one of them always
    0, and at EOF appends a mismatch marker.
  - The last stage (i = k−1) does not copy. It prints `yes` iff it saw
    no marker and its own counts match.
  - Each stage takes O(n) steps, at most ~256 per byte, so the total is
    O(k·n).
* (b) With s stages, each stage tracks ⌈(k−1)/s⌉ differences, two
  counters per difference, each bounded by n. Theorem 3's simulation
  then gives n^{O(1+k/s)}: about n^{2(k−1)/s+O(1)} by the FMR route.
  This inherits Theorem 3's caveat for C4.
* (c) One filter: L_k ∈ TIME(n^{O(k)}), by (b) with s = 1.

So for L_k the time with s stages is n^{Θ(1+k/s)} for fixed k and s.
The constants in the exponent do not match: the lower bound is
(k−1)/(3s) and the upper bound is about 2(k−1)/s + O(1). Linear time
needs between (k−1)/3 and k−1 stages.

**Is it a hierarchy?** Yes, in this sense. For every d there is a
language (L_k with k = 3d+2) that a pipe decides in linear time but no
single filter decides in time O(n^d). Single filters also have an
infinite degree hierarchy: L_k ∉ TIME₁(n^{(k−1)/3−ε}) but
L_k ∈ TIME₁(n^{ck}). So TIME₁(n^d) ⊊ TIME₁(n^{c′d}) for a constant c′
(roughly 6 to 13, depending on the simulation), infinitely often. This
holds for counter machines, and for C4 under Theorem 3's conjecture.

Caveats:

1. The steps between degrees are constant factors, not +1, because the
   lower and upper constants differ.
2. With one byte per kind, k ≤ 244 (bytes 11–254), so the hierarchy
   stops. For an infinite hierarchy, encode kind i as a fixed-length
   word (for example ⌈log₂ k⌉ bits over {a, b}). The fooling set is the
   same, n grows by a factor of log k, and the bounds become
   (n/(k log k))^{(k−1)/(3s)}.
3. Nothing new about Turing-machine time hierarchies follows. This is
   the counter-machine phenomenon of FMR 1968 (§3.3, §4.2, §5.1)
   restated for C4, with pipe stages in the role of counters.

## 5. Prior work and what is new

* **Fischer, Meyer, Rosenberg**, "Counter machines and counter
  languages", Math. Systems Theory 2(3):265–283, 1968
  (doi:10.1007/BF01694011). Thm 1.3(a) is the counting bound for one-way
  k-counter machines on {x a x^R}: time ≥ 2^{n/2k}. Thm 3.1 is the
  three-counter simulation of a Turing tape in base m (after P. C.
  Fischer, "Turing machines with restricted memory access", Inf.
  Control 9, 1966). Thm 3.2 is the time–space relation by counting
  configurations. Thm 4.3 says (a) a linear-time k-CM is simulated by a
  3-CM in time n^{k+2}, and (b) some language is real-time for k
  counters and needs T^{k/r} with r counters. Thm 5.1 is the real-time
  counter hierarchy (also Laing 1967). The counting bound (§1) and the degree
  hierarchy (§4), and the simulation in Theorem 3, are these
  results transplanted to C4.
* **Kahn**, "The semantics of a simple language for parallel
  programming", IFIP 1974; **Kahn and MacQueen**, "Coroutines and
  networks of parallel processes", IFIP 1977. These give the
  determinacy and the demand-driven (coroutine) schedule used in
  Lemma 2.
* **Kutrib, Malcher, Mereghetti, Palano**, iterated uniform
  finite-state transducers (CiE 2020; Fundam. Inform. 185(4), 2022,
  arXiv:2205.15631; TCS 969, 2023, on unary languages). Their model is
  the same length-preserving finite-state transducer applied for
  several sweeps. Constantly many sweeps give exactly the regular
  languages, which is the finite-state analogue of fusion. A growing
  number of sweeps gives an infinite sweep hierarchy, the analogue of
  "length is memory". A pipe of copies of one C4 filter is an iterated
  uniform *counter* transducer. It is not length-preserving, and each
  stage already has logarithmic memory.
* **Petersen**: "Simulations by time-bounded counter machines" (DLT
  2009, LNCS 5583; IJFCS 22, 2011), "Bounded counter languages"
  (arXiv:1204.0833), and "Efficient computation by three counter
  machines" (arXiv:1501.02212, multiplication in polynomial time on 3
  counters). These are the modern work on time-efficient counter
  simulations. Only the abstracts were checked here.
* **Communication complexity and streaming**: Kushilevitz–Nisan,
  *Communication Complexity*, 1997. The cut argument is one-way
  communication with one message. Unlike p-pass streaming, which gives
  2p−1 messages, a pipe gives a single message of Σ_j(state of stage j)
  bits, because data only flows downstream. Deterministic equality,
  palindromes and reversal need Ω(n) bits.
* **Iterative arrays**: S. N. Cole, "Real-time computation by
  n-dimensional iterative arrays of finite-state machines", IEEE Trans.
  Computers C-18, 1969. A linear array of finite machines recognises
  palindromes in real time, which is the "one cell per character" idea
  behind peel. This citation was not re-checked.

**What is new here** is modest and mostly in the C4 setting:

* the exact constants for C4: r·(T+258)^3, using the fact that a read
  kills r1;
* the observation that a pipe is a *one-message* protocol whose
  message is the k stage configurations, with Unix buffering, SIGPIPE
  and interactivity handled by Lemma 2;
* the 2^{Θ(n/k)} stage/time trade-off for palindromes, and its
  corollary that polynomial time needs Θ(n/log n) stages;
* the restatement of the FMR hierarchy with stages in place of
  counters;
* a working pipeline of real C4 programs (`peel.c4`, `verdict.c4`),
  with measurements, that turns `palindrome.c4`'s 257^n steps into
  O(n²).
