# Computed jumps modulo program length

Keep `+`, saturating `-`, and `>` on a ring of natural-number counters.
In a program of length L, `@` goes to the current value modulo L. Only
jumps wrap. Falling off the end halts, so the empty program halts too.
There is no I/O. This is a research variant. C4 itself is unchanged.

With [ordinary computed jumps](computed_jumps.md), every jump that
continues the run reads a value below L. With modulo jumps a counter
can hold xL for arbitrarily large x and still jump to address 0.

| Counters | Halting | Lean theorem |
|---|---|---|
| 1 | Decidable for arbitrary input | `Modulo.One.decideHalt_spec` |
| 2 | Undecidable even from all zeros | `Virtual.two_counters` |

## Two counters, four values

For a program of length L > 0, write the two counters as `xL + a` and
`yL + b`. The quotients x and y are unbounded register values. The
remainders a and b each range from 0 to L − 1 and can serve as bounded
virtual counters.

For example, with 100 instructions and counters (307, 512), the register
values are 3 and 5 and the remainders are 7 and 12. If the first counter
is current, `@` jumps to instruction 7. Both counters keep their values,
so 12 is still available when the program selects the second counter.
The program acts as a read-only lookup table. The selected remainder
determines where execution continues.

The four values share storage. For example, incrementing 399 to 400
changes both the quotient and the remainder. The simulation uses the
remainder as a timer while preserving the quotient, as shown below.
It does not establish that all four values can be updated independently.

## One counter

With one counter, look for a halt, an exact repeat, or two visits to
the same instruction with equal residues and a nondecreasing counter,
with the counter positive throughout the intervening segment. The last
case can repeat forever. Every decrement in the segment acts as ordinary
subtraction, and the extra multiple of L leaves every jump unchanged.

If an infinite run never repeats a state, it can visit zero only finitely
often, since the instruction address is bounded. In the remaining suffix
some instruction and residue pair recurs infinitely often. Its values
cannot decrease forever. This proves termination of the search.

## A timer with no spare counter

Here is a 25-command example. Spaces separate runs of commands.

```text
>@  >>>>>>>>  --  >+++>  @  +++++++
```

Start at instruction 10 with counters (35, 13), current first. The
first counter is 1 × 25 + 10. Each pass subtracts two, adds three to
the other counter and jumps through the first. Landing two positions
earlier adds two turns to the next pass. On two counters these turns
cancel.

| Instruction | Current | Other |
|---|---|---|
| 10 | 35 | 13 |
| 8 | 33 | 16 |
| 6 | 31 | 19 |
| 4 | 29 | 22 |
| 2 | 27 | 25 |
| 0 | 25 | 28 |
| 3 | 28 | 25 |

The first counter has kept its quotient of 1 throughout the five
passes. At address 0, `>@` switches to the second counter and uses
28 modulo 25 to reach address 3. This example starts inside one
routine. The full compiler builds its own starting state from zeros.

In general let L = m². Put `>@` at address u, followed by 2(m − 1)
turns and the body `--`, `>`, d increments or decrements, `>`, `@`.
Starting at u + 2m with that same remainder executes the body exactly
m times, then exits at u. The other counter changes by md, with
subtraction saturating at zero. In particular d = m changes a whole
register by one. Choosing d slightly larger or smaller also selects a
return address.

## Simulating a Minsky instruction

At the entry to instruction i the pointer selects the counter holding
yL + s, where s is the entry address. The other counter holds xL, with
x the register that this instruction acts on. An instruction can have
different successors depending on the value of x. Each outgoing edge
gets its own continuation at address j m. The compiler chooses j
below m so all of these addresses are in range.

**Increment.** Start the timer with d = m + j. The other counter
becomes xL + m(m + j) = (x + 1)L + j m. The exit `>@` jumps to j m.

**Decrement and test.** Turn to xL, decrement once, add a = 26m
and jump. The possible destinations are adjacent.

| x | Value at the jump | Address |
|---|---|---|
| Zero | a | a |
| Positive | xL + a − 1 | a − 1 |

At a − 1 there is a turn. Starting at a there are 24m decrements and
a jump. The positive case therefore operates on the original control
counter and jumps to s − 24m. In the zero case the decrements leave
2m on the data counter. At address 2m the program turns, subtracts
12m and jumps to s − 12m. These two sites lead into separate timers.

* In the zero case the timer adds m(j − 2) to 2m, giving j m.
* In the positive case a single increment restores xL + 26m. The
  timer subtracts m(m + 26 − j), giving (x − 1)L + j m.

Each timer starts 4m positions below its entry site. The entry code
makes the one-unit correction if needed and subtracts 4m from the
control counter. The timer then consumes another 2m of its remainder.
The resulting remainder u is known at compile time. No subtraction
borrows from the stored register.

**Return.** At j m the two counters hold x′L + j m and yL + u.
The continuation subtracts the old remainders and sets the entry
address for the next instruction. It can put that address on either
counter, according to which register the next instruction uses.
The next entry therefore satisfies the same invariant. Missing source
targets all go to a final strip of increments that falls off the end.

## Layout and startup

The address space is deliberately generous. For n > 0 source
instructions, including any input prefix, the compiler uses

```text
N     = 64(n + 2)
j₀    = 4N
jᵢ₊₁  = 4jᵢ
m     = j₂ₙ + 1
L     = m²
```

Source instruction i starts at 64(i + 2)m. The continuation addresses
grow geometrically because the continuation at j m must have room
for a literal run of up to j m decrements. The last address j₂ₙ m
starts the halt strip. `Virtual.layout` proves that all the pieces fit
without overlap, and `Virtual.Plan.sound` proves that padding the gaps
preserves the code at each address.

The first commands are 2N − 1 turns, m increments, a turn, two
increments and a jump. Starting at address 2i with values (2i, im)
for i < N, this advances to address 2(i + 1) with values
(2(i + 1), (i + 1)m). At 2N the program skips the first increment as
well as the turns. It now jumps to Nm + 2. A final sequence of
decrements and turns establishes the first instruction's entry state.
The empty source compiles to the empty program.

This construction prioritises a simple proof. Even one source
instruction produces 151,019,521 commands. The proofs reason about the
pieces symbolically. Running the test suite does not allocate that list.

## What Lean checks

Run `lake build Guards` in `lean/`. The examples in
[`Guards.lean`](../lean/Guards.lean) include the 25-command timer.

| File | Result |
|---|---|
| [Modulo.lean](../lean/Guards/Modulo.lean) | The one-counter decider and its correctness proof |
| [Virtual.lean](../lean/Guards/Virtual.lean) | Two-counter execution, timer and assembler |
| [VirtualLayout.lean](../lean/Guards/VirtualLayout.lean) | Compiler and bounds on every piece |
| [VirtualStep.lean](../lean/Guards/VirtualStep.lean) | Zero test, register updates, continuations and halt strip |
| [VirtualResults.lean](../lean/Guards/VirtualResults.lean) | Startup, simulation, source input and halting equivalence |

`Virtual.two_counters` states that for every source program g and inputs
x and y, the translated list of four kinds of commands finishes from
(0, 0) exactly when [the source machine](../lean/Guards/MixedLoops.lean)
halts from (0, x, y). The compiler prepends increments for the inputs
and relocates all targets. The final statement uses one rule per
instruction. `Virtual.direct` connects these rules to the proof that
groups instructions up to the next jump. Every simulated source step
takes at least one jump, so an infinite computation cannot disappear
in the translation.

As in the [fixed-jump proofs](goto.md), universality and undecidability
of the source Minsky model are the external result. The earlier
[20-counter Python experiment](modulo_prototype.md) is independent of
the Lean construction.
