# Research directions

Questions about C4 that might interest people working on programming
languages and formal methods. Some are partly answered in the other documents
here. [Related work](related_work.md) compares C4 with several other
counter machines and explains which results depend on the instruction set.

## Partly answered

- **Turing completeness** ([turing_completeness.md](turing_completeness.md)).
  Three counters are enough, and with two, halting is decidable for
  balanced programs without I/O. Both are proved in Lean
  ([two_counter_decidability.md](two_counter_decidability.md)). Still open:
  the two-counter result with unbalanced brackets and I/O, in Lean.
- **Two-counter functions.** [The output theorem](two_counter_functions.md)
  gives a necessary condition on total unary functions. Which of the
  functions satisfying it can actually be computed? Can we bound the
  constants in the quadratic running time in terms of program length?
- **Pipes** ([pipes.md](pipes.md)). A single program or a fixed pipe needs
  exponential time for palindromes, and a pipe that grows with the input
  doesn't. Still open: whether one 4-counter C4 program can simulate a fixed
  pipe with only polynomial slowdown. This is proved for counter machines
  with arbitrary jumps, but C4's structured loops seem to need a fifth
  counter.
- **Shortest programs** ([shortest_programs.md](shortest_programs.md)). The
  checkers behind the busy beaver proofs could also prove that a program
  computes a function for every input, not just the tested ones, and that
  nothing shorter does. That would be verified superoptimisation.

## Open

- **Which proof methods each size needs.** Every non-halting program up to
  size 13 is proved with facts about single counters ("this counter is 0, 1,
  …, or large"). At size 14 that seems to stop working: `+[>++[->+>]>>]`
  appears to need a relation between two counters. Two-parameter patterns first appear at
  size 16, and remainder classes at size 17. Finding the smallest program
  that needs each kind of invariant, and proving that it does, would give a
  measured hierarchy of termination arguments.
- **Termination benchmarks.** The open size-18 programs, translated into
  integer programs, could test existing termination and non-termination
  tools.
- **Smallest cryptid.** Find the smallest C4 program whose halting is
  equivalent to an open problem. The size-18 champion iterates a 3/2 map but
  halts, because one of its counters keeps being reset. A cryptid also needs
  a counter that drifts, as bbchallenge's Antihydra has.
- **Loop nesting.** [Depth 2 suffices](loop_depth.md) on three and four
  counters. With two counters and both loop guards, depth 1 is decidable
  and depth 4 suffices. What happens at depths 2 and 3? Is equivalence
  decidable for ordinary depth-1 programs?
- **Loop-free code.** On one counter, `+-` cancels but `-+` doesn't: loop-free
  code is the bicyclic monoid. This gives a normal form and a complete
  equivalence check for loop-free code.
