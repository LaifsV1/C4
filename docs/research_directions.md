# Research directions

Questions about C4 that might interest people working on programming
languages and formal methods. Some are partly answered in the other documents
here. [Related work](related_work.md) compares C4 with several other
counter machines and explains which results depend on the instruction set.
“Open” here means unresolved in this project. Some questions may
already have answers in the literature.

## Partly answered

- **Turing completeness** ([turing_completeness.md](turing_completeness.md)).
  Three counters are enough, and with two, halting is decidable for
  balanced programs without I/O. Both are proved in Lean
  ([two_counter_decidability.md](two_counter_decidability.md)). Still open:
  the two-counter result with unbalanced brackets and I/O, in Lean.
- **Two-counter functions.** [The output theorem](two_counter_functions.md)
  rules out parity and primality even though division by two is possible.
  Every total unary function computed under those conventions is eventually
  constant or satisfies `f(x + K) = f(x) + D` for all sufficiently large x
  and some positive K and D. Which functions satisfying this condition
  can actually be computed? Can we bound the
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

## How much control flow do two counters need?

The [C2 and C2L interpreters](../variants/README.md) illustrate two
ways to make two counters universal. The following results are proved
in Lean for programs without I/O.

| Control flow | Result on two counters |
|---|---|
| [Balanced loops](loop_guards.md) | Either guard alone gives decidable halting. Both together suffice for universality, as do ordinary loops with a one-armed zero test. |
| [Fixed jumps](goto.md) | Jumping on nonzero suffices for universality. Jumping on zero alone gives decidable halting. |
| [Computed jumps](computed_jumps.md) | Halting is decidable on any finite ring if an out-of-range jump halts. |
| [Modulo jumps](modulo_jumps.md) | Wrapping the address modulo program length gives universality. On one counter, halting remains decidable. |

### Questions about the instruction set

- **How many jumps?** With only one fixed conditional jump in the
  program, halting is decidable even if execution visits it infinitely
  often. How many jump-if-nonzero instructions suffice for universality?
  In C2, count occurrences of `@` and distinct destinations separately.
  A single `@` can reach many instructions.
- **Which addresses?** What happens if `@` jumps to `x mod k` for a
  fixed positive k independent of program length? What if it jumps to
  `(pc + x) mod L` or `(pc - x) mod L`? Here x is the current counter,
  pc the address of the jump and L the program length. In each version,
  falling off the end still halts.
- **Can three commands suffice?** First prove in Lean that deleting
  any one of `+ - > @` from C2 gives decidable halting. Then consider
  changing the jump itself. With increment alone, the difference
  `A - B` can go up or down. What could a jump that tests `A = B`
  do with that information?

### What can the program observe?

In the [two-counter simulation](modulo_jumps.md#two-counters-four-values),
`xL + a` and `yL + b` store two unbounded register values and two bounded
remainders. At the start of each simulated instruction one remainder is
zero and the other is the entry address. During the instruction both can
be nonzero. Could a simulation keep at least one remainder zero after
**every** command, allowing either counter to take that role?

Counting virtual registers alone leaves the allowed operations unclear.
The following arguments suggest more precise restrictions to formalise
in Lean. They are informal here.

- **Remove decrement.** For a nonempty program the instruction address,
  pointer and counter residues modulo L determine the next such state.
  There are finitely many of these states. Even if the counters grow
  forever, a repeat decides nontermination.
- **Always jump through the first physical counter.** The second counter
  can change but can never affect control flow. Keep the pointer in the
  finite control and track only the first counter.
- **Allow one unbounded counter and any finite number of bounded ones.**
  Give each bounded counter a known maximum and make increment stop
  there. The bounded values, pointer, instruction address and remainder
  of the unbounded counter fit in the finite control. Only its quotient
  remains unbounded. Can we adapt the [one-counter decider](../lean/Guards/Modulo.lean)
  to this model?

### How short can the translation be?

The [Lean compiler](../lean/Guards/VirtualLayout.lean) gives each branch
its own return address. Those addresses grow geometrically to leave room
for runs of decrements. Even a one-instruction source produces 151,019,521
commands. Can branches share return code? Can we prove a polynomial or
linear bound on output length, counting the unary input prefix as part
of the source?

## Deferred

- **Complexity of the halting deciders.** For ordinary computed jumps
  the [bound on halting runs](computed_jumps.md) is polynomial in program
  length for a fixed ring size. How tight is it? For the other decidable
  variants, distinguish the cost of deciding halting from the number of
  steps the program takes, and specify how input counters are encoded.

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
