# C4: A 4-Counter Machine Language
Here is an interpreter (or emulator) for a 4-counter machine language I
call `C4`. It's based on [BF](https://en.wikipedia.org/wiki/Brainfuck) syntax. The interpreter is written in OCaml.

Given two counters can emulate a stack of 1s and 0s, four counters are
capable of emulating a Turing Machine with alphabet `{0,1}`. Two counters 
are actually enough to be Turing Complete, done by simulating four
counters using two, but that would make programming very hard.

## Compiling the C4 interpreter
Counters use [Zarith](https://github.com/ocaml/Zarith) for arbitrary-size
integers (`opam install zarith`). From the `src` directory:

    cd src
    ocamlfind ocamlc -package zarith -linkpkg C4.ml -o c4

## Usage
The following executes a given file:

    ./c4 <file_name>

or runs a program given as a string (single quotes, since the shell
treats `>` as a redirect):

    ./c4 -e '<program>'

The interpreter can also be loaded into the OCaml toplevel, where
`run "<program>"` returns the final machine configuration:

    #use "topfind";;
    #require "zarith";;
    #install_printer Z.pp_print;;
    #use "C4.ml";;
    run "++++++++.";;

Programs are text files written in `C4`. Characters that are not
commands will be ignored. Only `>`,`+`,`-`,`[`,`]`,`.` and `,` are
recognised as commands. Sample programs are provided in `/programs`.

## C4 Syntax
The following commands are available:
- `>` next register (starting at `r1`, it loops from `r4` to `r1`)
- `+` increment current register indefinitely
- `-` decrement current register up to 0
- `[` jump target; skips past the matching `]` if current register is zero
- `]` jumps to matching `[` if current register is not zero
- `.` writes the current register minus 1 to stdout as a byte (modulo 256)
- `,` reads one byte from stdin plus 1 into the current register (0 at end of input)

Internally, the interpreter implements an abstract machine for the
4-counter machine. The abstract machine has configurations 
`(r1,r2,r3,r4,s1,s2)` which contain four counters and 2 program
stacks that contain the commands to run. Counters hold a natural number
of arbitrary size. Transitions implement the semantics described above.

## I/O
`,` and `.` read and write raw bytes, which makes every C4 program a Unix filter:

    $ echo 'hello' | ./c4 cat.c4        # cat.c4: ,[.,]
    hello

I/O is shifted by one so that 0 can mean end of input, like C's EOF = -1:
byte b is stored as b+1, and a register holding n writes byte n-1. So to
print `A` (65) a register must hold 66, and reading `A` stores 66.

If the program file can't be read, `c4` prints an error and exits with code 1.

## Programs
Sample programs in `/programs`:
- `hello_world.c4` prints `HELLO WORLD!`
- `cat.c4` copies stdin to stdout
- `ord.c4` prints the value of each input byte in decimal, one per line:

      $ printf 'A\n' | ./c4 ord.c4
      65
      10

- `wc_c.c4` and `wc_l.c4` count the bytes and lines of the input,
  like `wc -c` and `wc -l`. They take time linear in the input size,
  about 5 seconds per megabyte with a native build:

      $ seq 1000 | ./c4 wc_l.c4
      1000

- `dos2unix.c4` turns DOS line endings into Unix ones, dropping each
  carriage return that comes right before a newline. It takes about a
  minute per megabyte with a native build.

- `upper.c4` and `lower.c4` change the case of ASCII letters, like
  `tr a-z A-Z` and `tr A-Z a-z`. Every other byte is copied unchanged,
  so UTF-8 text is safe but accented letters keep their case. They
  take about 20 seconds per megabyte of text with a native build:

      $ echo 'Hello, World!' | ./c4 upper.c4
      HELLO, WORLD!

- `palindrome.c4` reads one line and prints `yes` if it is a palindrome
  and `no` otherwise. It keeps the line as a single base-257 number, so
  it takes time exponential in the line length: each extra character
  makes it about 257 times slower. With a native build, 3 characters
  take 3 seconds, 4 take 14 minutes, 5 about 2.5 days and 6 about 2
  years.

## Sample Program: HELLO WORLD!

    ++++++++>+++++++++[->>>[->>+>+>]>>>[->+>>>]
	>>]>+.---.+++++++..+++.+[-->+>>>]>--------.[
	->++>>>]>++++++++++++++.--------.+++.------.
	--------.[-->+>>>]>-.
