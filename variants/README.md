# C4 variants

Each interpreter fits in one OCaml file. All three languages are Turing
complete. The Lean proofs concern the languages. The interpreters here
are separate implementations.

| Language | Counters | Control flow | Why it's universal |
|---|---:|---|---|
| [C2](C2.ml) | 2 | Modulo jumps | [Two-counter simulation](../docs/modulo_jumps.md) |
| [C2L](C2L.ml) | 2 | Loops on zero and nonzero | [Complementary guards](../docs/loop_guards.md) |
| [C4++](C4pp.ml) | 4 | Both loops, a conditional and jumps | Includes [C4](../docs/turing_completeness.md) |

From this directory, with OCaml, findlib and Zarith installed, run

    ocamlfind ocamlc -package zarith -linkpkg C2.ml -o c2
    ocamlfind ocamlc -package zarith -linkpkg C2L.ml -o c2l
    ocamlfind ocamlc -package zarith -linkpkg C4pp.ml -o c4++

Pass a file name or use `-e` with a quoted program. Suggested file
extensions are `.c2`, `.c2l` and `.c4pp`. Each interpreter also provides
`run` in the OCaml toplevel, returning the final counters, current first.

All counters start at zero. `+` increments, `-` decrements down to zero
and `>` moves to the next counter on the ring. Falling off the end halts.
Unrecognised characters are ignored. Only commands count towards the
program length. C2 and C2L have no I/O commands, so their interpreters
print both counters on termination, current first.

## C2

The fourth command is `@`. It jumps to the current counter modulo the
program length, counting instructions from zero. It takes no operand.

    ./c2 -e '+++>++'    # prints 2 3
    ./c2 -e '++@'       # jumps to itself forever

## C2L

`[P]` runs P while the current counter is nonzero. `(P)` runs P while
it is zero. Each loop tests whichever counter is current at the time.
Delimiters must match and may nest.

    ./c2l -e '+++[->+>](+)'    # prints 1 3

The first loop transfers three units to the other counter. The second
loop increments the now empty counter once.

## C4++

C4++ keeps [C4's commands and byte I/O](../README.md), including `[P]`.
It also accepts the following commands.

| Command | Meaning |
|---|---|
| `(P)` | Run P while the current counter is zero |
| `{P}` | Run P once if the current counter is zero |
| `@` | Jump to the current counter modulo program length |
| `@n` | Jump to instruction n |
| `?n` | Jump to instruction n if the current counter is nonzero |
| `!n` | Jump to instruction n if the current counter is zero |

A fixed address is a decimal number immediately following the command.
The command and its digits occupy one instruction. Addresses start at
zero. An out-of-range fixed jump halts. A failed test falls through.
Delimiters must match, even in skipped code. Characters such as parentheses
that C4 ignores now have meaning, so check comments in existing programs.

    printf A | ./c4++ -e ',+.'       # prints B
    printf A | ./c4++ -e ',?3+.'     # prints A
