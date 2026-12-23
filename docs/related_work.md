# Related work

C4 has natural-number counters on a ring. Decrement stops at zero, `>`
moves to the next counter and both brackets test the current counter.
The comparisons below are for balanced programs without I/O. Three details
matter when comparing results across languages. What can cause a jump?
How is the input supplied? Does size mean the length of the program, the
value of a counter or the number of bits in that value?

Each paper heading is followed by a link to the full text used here. The
section and theorem numbers refer to those versions.

## Andrej Dudenhefner, Certified Decision Procedures for Two-Counter Machines

[FSCD 2022, Remark 1 and Theorems 6 and 21](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf)

In the instruction set in Remark 1, a successful decrement falls through
and a failed decrement jumps. If both counters exceed the program length,
neither can reach zero before execution falls off the end or halts.
Dudenhefner explains why halting with two counters is decidable for that
machine. In his CM2 model a successful decrement jumps and a failed one
falls through. Halting is undecidable for CM2 (Theorem 6), but decidable
for reversible CM2 (Theorem 21). The paper gives mechanised proofs in Coq.

This is a useful comparison for [C4's loop guards](loop_guards.md).
A CM2 decrement both changes a counter and chooses a successor. A C4
bracket leaves the counter alone and its destination is fixed by bracket
matching. The [jump-if-zero variant](goto.md) separates decrement from
the test and allows arbitrary targets. The same bound on how far a
counter can drop between jumps helps decide halting there too.

## Holger Petersen, Efficient Computation by Three Counter Machines

[arXiv:1501.02212, multiplication algorithm and Theorem 1](https://arxiv.org/pdf/1501.02212v1)

Petersen starts with two numbers in separate counters and uses the third
as scratch space. His multiplication algorithm packs data into the digits
of a counter and uses parity to decide when to add. Theorem 1 identifies
the two-argument functions computable in polynomial time on his three-counter
machines with those computable in deterministic linear space on a Turing
machine with binary input and output.

The polynomial is in the **values** of the inputs. A loop taking x steps
is linear in x and can take exponentially many steps in the length of its
binary representation. Petersen also has conditional decrement and
unconditional jumps. C4's [three-counter simulation](turing_completeness.md)
proves a halting equivalence and makes no such efficiency guarantee.

## Marzio De Biasi and Abuzer Yakaryılmaz, Unary languages recognized by two-way one-counter automata

[arXiv:1311.0849v2, “Unary 2D1CAs versus two-counter machines”, Lemma 8](https://arxiv.org/pdf/1311.0849v2)

The input head of a two-way automaton can act as a second, bounded
counter. Lemma 8 gives a way to recognise a property of the length n of a
unary input. Repeated division by k produces the digits of n from least
significant to most significant. A finite automaton reads the remainders.
The authors discuss which languages this gives for both machine models.

For example, the first binary digit already gives parity. The finite
control can remember that digit. Asking a C4 program to start at (n, 0)
and leave a 0 or 1 in a specified counter on every input is a different
output convention. See the [parity proof](two_counter_functions.md).
The paper also discusses the effect of replacing an
input length x by 2^x.

## Jérôme Leroux and Grégoire Sutre, Flat counter automata almost everywhere!

[Dagstuhl Seminar Proceedings 06081, Theorem 3.4 and Corollary 4.4](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06081/DagSemProc.06081.4/DagSemProc.06081.4.pdf)

The authors ask whether a finite collection of path descriptions, with
parts that can repeat, covers the reachability relation. Theorem 3.4
relates flatness to the existence of a terminating run of their
acceleration procedures. Corollary 4.4 gives effective semilinearity of
the global reachability relation for globally flat counter machines.

In [C4](loop_depth.md), depth 1 is a condition on the program text. The
paper's notion allows a machine with nested loops to qualify if simpler
paths suffice to describe reachability. This distinction matters if we
want to compare two programs on all inputs. Deciding halting separately
on each input gives no finite description of all the input/output pairs.

## Radu Iosif and Arnaud Sangnier, How hard is it to verify flat affine counter systems with the finite monoid property?

[arXiv:1605.05836v1, Section 2 and Theorem 3](https://arxiv.org/pdf/1605.05836v1)

Each control state lies on at most one simple cycle. Transitions have
linear guards and affine updates, and the update matrices generate a
finite monoid. Theorem 3 gives a Σ₂ᴾ-completeness result for reachability
in this class.

Rotation in C4 is a permutation and increment is a translation. The
awkward operation is saturating decrement, max(x − 1, 0). Splitting it
into two guarded transitions inside a loop can put the same control state
on two simple cycles. A reduction that uses this split would have to
recover flatness before applying the theorem.

## Alain Finkel, Jérôme Leroux and Grégoire Sutre, Reachability for Two-Counter Machines with One Test and One Reset

[FSTTCS 2018, Figure 1 and Theorem 14](https://drops.dagstuhl.de/storage/00lipics/lipics-vol122-fsttcs2018/LIPIcs.FSTTCS.2018.31/LIPIcs.FSTTCS.2018.31.pdf)

Their two-dimensional vector addition systems can test the first counter
for zero and reset the second to zero. Theorem 14 gives an effective
Presburger formula for the reachability relation. Such a formula describes
all pairs of starting and reachable configurations at once.

“One test” refers to the counter that can be tested. The operation can
occur at many program locations. In C4, even a single occurrence of a
zero test can examine different counters on different visits because
`>` changes which counter is current.

## Pascal Michel, The Busy Beaver Competition: a historical survey

[arXiv:0906.3749v7, definition of S and Σ](https://arxiv.org/pdf/0906.3749v7)

Michel distinguishes the maximum running time S from the maximum number
of nonblank symbols left on the tape, Σ. Both maxima range over halting
machines started on a blank tape. The parameters are the number of states
and the alphabet size.

[C4's busy beaver](busy_beaver.md) measures steps, like S. It fixes the
number of counters and varies the number of commands. A bound for one
fixed program as the input grows can have a constant that depends on the
whole program. It therefore says little on its own about the growth of
[the two-counter busy beaver](turing_completeness.md) from zero inputs.

## The bbchallenge Collaboration, Determination of the fifth Busy Beaver value

[arXiv:2509.12337v2, Theorem 1.1, Sections 4–6 and Appendix D](https://arxiv.org/pdf/2509.12337v2)

The Coq proof establishes S(5) = 47,176,870 for five-state, two-symbol
Turing machines. The authors describe the order in which they try
different halting and nonhalting checks. Thirteen machines needed
individual nonhalting proofs.

The same distinction between search and proof matters for
[C4's Lean checks](busy_beaver_proofs.md). Finding a program that runs
for a long time gives a lower bound. Proving the maximum also requires
covering every candidate and accounting for programs that run forever.
