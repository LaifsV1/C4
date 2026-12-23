# C4: A 4-Counter Machine Language

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24874959.svg)](https://doi.org/10.5281/zenodo.24874959)

Here is an interpreter (or emulator) for a 4-counter machine language I
call `C4`. It's based on [BF](https://en.wikipedia.org/wiki/Brainfuck) syntax. The interpreter is written in OCaml.

C4 was inspired by Minsky's theorem that two unbounded counters and
conditional jumps suffice for Turing completeness. How many counters
do we need if we have only C4's `[ ]` loops? [Three are enough](docs/turing_completeness.md).
With two, [halting is decidable](lean/counters/Counters/Main.lean)
for programs with matched brackets and no I/O.

Two counters suffice again if we replace the brackets with a `goto`
that jumps to a [fixed address when the current counter is nonzero](lean/Guards/GotoResults.lean).
A second variant needs just four commands, `+`, `-`, `>` and `@`.
Here `@` jumps to the [current counter modulo the program length](lean/Guards/VirtualResults.lean).
Both variants can simulate any two-counter Minsky machine.

These results are proved in Lean.

See [variants/](variants/README.md) for the C2, C2L and C4++ interpreters.

## Compiling the C4 interpreter
Counters use [Zarith](https://github.com/ocaml/Zarith) for arbitrary-size
integers (`opam install zarith`). From the `src` directory:

    cd src
    ocamlfind ocamlc -package zarith -linkpkg C4.ml -o c4

This builds OCaml bytecode, run by OCaml's virtual machine. For a native
build, about 4 times faster, use `ocamlopt` instead:

    ocamlfind ocamlopt -package zarith -linkpkg C4.ml -o c4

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

    hello_world.c4       prints HELLO WORLD!
    cat.c4               copies input to output
    ord.c4               prints the value of each input byte, one per line
    hexdump.c4           prints the input in hexadecimal, like xxd -p
    wc_c.c4              counts bytes, like wc -c
    wc_l.c4              counts lines, like wc -l
    sum.c4               adds up the whole numbers in the input
    gcd.c4               prints the greatest common divisor of the numbers
    dos2unix.c4          turns DOS line endings into Unix ones
    unix2dos.c4          turns Unix line endings into DOS ones
    upper.c4             uppercases ASCII letters, like tr a-z A-Z
    lower.c4             lowercases ASCII letters, like tr A-Z a-z
    squeeze.c4           squeezes runs of spaces, like tr -s ' '
    blank.c4             squeezes runs of blank lines, like cat -s
    rot13.c4             applies ROT13, so running it twice undoes it
    parens.c4            prints yes if the parentheses are balanced, no if not
    palindrome.c4        prints yes if a line is a palindrome, no if not
    tictactoe.c4         plays tic-tac-toe: type a cell from 1 to 9 and press Enter
    quine.c4             prints its own source code
    sierpinski_ascii.c4  draws the Sierpinski triangle
    grid.c4              prints the points for mandelbrot_ascii.c4 and tricorn_ascii.c4 to draw
    mandelbrot_ascii.c4  draws the Mandelbrot set, see below
    tricorn_ascii.c4     draws the tricorn, the Mandelbrot set with z flipped
    rule110.c4           runs the Rule 110 cellular automaton, see below
    dragon.c4            prints the dragon curve as an SVG image
    quadratic_family/    draws the Mandelbrot and Julia sets as SVG images, see below
    raycaster/           walks a 3D maze in the terminal, see below
    shooter3d/           shoots drones in the 3D maze, see below

For example:

    $ seq 1000 | ./c4 wc_l.c4
    1000
    $ echo 'Hello, World!' | ./c4 rot13.c4
    Uryyb, Jbeyq!
    $ ./c4 quine.c4 | cmp - quine.c4 && echo same
    same

With a native build, most programs take 5 seconds (`wc_c.c4`) to a
minute (`dos2unix.c4`) per megabyte of input. `sum.c4` takes about half
a second per million in the total. `palindrome.c4` keeps the whole line
as one base-257 number, so each extra character makes it about 257 times
slower: 4 characters take 14 minutes and 6 about 2 years.

## Programs as Images
`tools/c4png.py` turns a program into a PNG with one pixel per command,
and back. Each command is a 3-bit colour, one bit each for red, green
and blue: `>` blue, `+` green, `-` cyan, `[` red, `]` magenta, `.`
yellow, `,` white, and black pads the last row. Comments are lost.
Some programs are in `/images`.

    python3 c4png.py hello_world.c4 > hello_world.png     # one pixel per command
    python3 c4png.py hello_world.c4 24 > hello_world.png  # 24 by 24 squares
    python3 c4png.py hello_world.png > hello_world.c4     # back to a program
    ./c4 <(python3 c4png.py hello_world.png)              # run an image

| `sierpinski_ascii.c4`: 24 KB → 0.9 KB | `mandelbrot_ascii.c4`: 172 KB → 3.4 KB |
|---|---|
| <img src="images/sierpinski_ascii.png" width="200"> | <img src="images/mandelbrot_ascii.png" width="200"> |

## Sample Program: HELLO WORLD!

    ++++++++>+++++++++[->>>[->>+>+>]>>>[->+>>>]
	>>]>+.---.+++++++..+++.+[-->+>>>]>--------.[
	->++>>>]>++++++++++++++.--------.+++.------.
	--------.[-->+>>>]>-.

<img src="images/hello_world.png" width="200">

## Sample Program: ASCII Mandelbrot
`grid.c4` prints the points for `mandelbrot_ascii.c4` to draw. With a
native build this takes about 6 minutes:

    $ ./c4 grid.c4 | ./c4 mandelbrot_ascii.c4
               ......................................::::::::::::::::::.............
             ......................................::::::::::====--::::::::.........
             ..................................::::::::::::--++++==##::::::::.......
           ..................................::::::::::::::--==++**----::::::::.....
           ..............................::::::::::::::::--##==##**==--::::::::::...
         ............................::::::::::::--------==##########==----::::::::.
       ............................::::::::::::--####==############%%##++------@@:::
       ........................::::::::::::----**####%%##################**##++##--:
       ......................::::::::::::::----==##############################%%--:
       ..................::::::::::::::------==++##############################==--:
     ..................::::------::----------##################################++==:
     ......::::::::::::::--==####**######==++####################################==:
     ..::::::::::::::::----++##############%%######################################-
     ..::::::::::::::::--====##################################################%%--:
     ::::::::::::::--==++==####################################################**--:
     ::::::::------====%%######################################################----:
     ::--------------##########################################################==--:
     ::::::::--------==%%**######################################################--:
     ::::::::::::::::--==++%%############@@######################################--:
     ..::::::::::::::::--====##########++++######################################++:
     ....::::::::::::::----++##++####%%====**####################################==:
     ................::::##--------::------==##################################----:
       ..................::::::::::::::::----==++%%############################==--:
       ....................::::::::::::::------==################################:::
       ........................::::::::::::::--######++##################==++====:::
       ..........................::::::::::::::%%##**==**++########**====------::::.
         ............................::::::::::::--------++++######**----::::::::::.
           ..............................::::::::::::::::--++++##++==::::::::::.....
           ................................::::::::::::::::--==@@==--::::::::::.....
             ..................................::::::::::::----**++##::::::::.......
             ....................................::::::::::--==----::::::...........
               ......................................::::::::::::::::::.............

`tricorn_ascii.c4` draws the tricorn the same way, in about a minute:

    $ ./c4 grid.c4 | ./c4 tricorn_ascii.c4
                             ..................................
                         ......................................::::
                     ........................................::--::....
                   ........................................::--##::......
                 ........................................::::**::::........
             ........................................::--==##::::..............
             ........................................++==####--................
           ......................................::::########--..................
           ....................................::::--######==::..................
         ....................................::::--########--::....................
         ................................::::::::==######--::......................
       ............................::::::::::--**######--::::.......................
       ........................::::::::::--==##########--::::.......................
       ................::::::::::::::----++##########==::::.........................
       ....::::::::::==**----------==++##############==::::::.......................
       ::::::::::====################################==::::::.......................
       ::::::::::--==**####**====++**################==::::::.......................
       ........::::::==----::::--------==**##########==::::::.......................
       ..................::::::::::::::----++########==::::::.......................
       ........................::::::::::::--==########--::::.......................
       ............................::::::::::--==######==::::.......................
         ..................................::::::--######**::......................
         ....................................::::::--######--::....................
           ......................................::--++####**::..................
           ........................................::######%%--..................
             ........................................::++####--::..............
             ..........................................--==##--::..............
                 ........................................::::##::::........
                   ........................................::----::......
                     ........................................::--::....
                         ......................................::::
                             ..................................

## Sample Program: Dragon Curve
With a native build this takes about 2 and a half minutes:

    $ ./c4 dragon.c4 > dragon.svg

<img src="images/dragon.svg" width="400">

## Sample Program: Tic-Tac-Toe
You play X and move first. C4 completes its own line if it can, else
blocks yours, else takes the centre, a corner or a side. With a native
build it takes a few seconds per move:

    $ ./c4 tictactoe.c4
     1 | 2 | 3
    ---+---+---
     4 | 5 | 6
    ---+---+---
     7 | 8 | 9
    Your move: 1
     X | 2 | 3
    ---+---+---
     4 | O | 6
    ---+---+---
     7 | 8 | 9
    Your move: 2
     X | X | O
    ---+---+---
     4 | O | 6
    ---+---+---
     7 | 8 | 9
    Your move: 9
     X | X | O
    ---+---+---
     4 | O | 6
    ---+---+---
     O | 8 | X
    C4 wins!

## Sample Program: Rule 110
`rule110.c4` runs Rule 110, a cellular automaton that is Turing complete.
Each copy in a pipe adds a generation, so 32 copies draw 32 rows:

    $ ./c4 rule110.c4 < /dev/null | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4 | ./c4 rule110.c4
                                   #
                                  ##
                                 ###
                                ## #
                               #####
                              ##   #
                             ###  ##
                            ## # ###
                           ####### #
                          ##     ###
                         ###    ## #
                        ## #   #####
                       #####  ##   #
                      ##   # ###  ##
                     ###  #### # ###
                    ## # ##  ##### #
                   ######## ##   ###
                  ##      ####  ## #
                 ###     ##  # #####
                ## #    ### ####   #
               #####   ## ###  #  ##
              ##   #  ##### # ## ###
             ###  ## ##   ######## #
            ## # ######  ##      ###
           #######    # ###     ## #
          ##     #   #### #    #####
         ###    ##  ##  ###   ##   #
        ## #   ### ### ## #  ###  ##
       #####  ## ### ###### ## # ###
      ##   # ##### ###    ######## #
     ###  ####   ### #   ##      ###
    ## # ##  #  ## ###  ###     ## #

## Sample Program: Mandelbrot and Julia Sets
The programs in `quadratic_family/` repeat z = z² + c for every point
and draw the result in colour. The first program prints the starting
points, and each round of `step1.c4`, `step2.c4` and `step3.c4` is one
iteration. Piping is not pure C4. A single C4 program could draw this
too, as `mandelbrot_ascii.c4` does, but it would have to pack every
value into its four counters, and that is much slower. The pipe instead
carries each point's values from one program to the next, like a
conveyor belt. With a native build this takes about a minute:

    ./c4 mandelbrot.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 | ./c4 step1.c4 | ./c4 step2.c4 | ./c4 step3.c4 |
    ./c4 svg.c4 > mandelbrot.svg

`mandelbrot.c4` gives each point its own c and starts z at 0. The Julia
sets use one c for every point and start z at the point: replace
`mandelbrot.c4` with `rabbit.c4`, `san_marco.c4` or `dendrite.c4`.

| `mandelbrot.c4` | `rabbit.c4` |
|---|---|
| <img src="images/quadratic_family/mandelbrot.svg" width="300"> | <img src="images/quadratic_family/rabbit.svg" width="300"> |
| `san_marco.c4` | `dendrite.c4` |
| <img src="images/quadratic_family/san_marco.svg" width="300"> | <img src="images/quadratic_family/dendrite.svg" width="300"> |

The programs as images, one pixel per command:

| Starting point | Image | Pipe | Image |
|---|---|---|---|
| `mandelbrot.c4`<br>749 B → 148 B | <img src="images/quadratic_family/mandelbrot.png" width="50" height="50"> | `step1.c4`<br>2.1 KB → 281 B | <img src="images/quadratic_family/step1.png" width="50" height="50"> |
| `rabbit.c4`<br>977 B → 170 B | <img src="images/quadratic_family/rabbit.png" width="50" height="50"> | `step2.c4`<br>2.2 KB → 290 B | <img src="images/quadratic_family/step2.png" width="50" height="50"> |
| `san_marco.c4`<br>893 B → 174 B | <img src="images/quadratic_family/san_marco.png" width="50" height="50"> | `step3.c4`<br>1.7 KB → 244 B | <img src="images/quadratic_family/step3.png" width="50" height="50"> |
| `dendrite.c4`<br>999 B → 169 B | <img src="images/quadratic_family/dendrite.png" width="50" height="50"> | `svg.c4`<br>173 KB → 4.8 KB | <img src="images/quadratic_family/svg.png" width="50" height="50"> |

## Sample Program: 3D Maze
The programs in `raycaster/` draw a maze in 3D like Wolfenstein 3D: each
screen column casts a ray that steps from grid line to grid line until it
hits a wall. Tap `w` and `s` to step and `a` and `d` to turn, about a third
of a second per step with a native build, in a terminal of at least 64 by 25.
Press Ctrl+C to quit:

    stty -icanon -echo
    ./c4 game.c4 | ./c4 unpack.c4 | ./c4 fan.c4 | ./c4 rays.c4 | ./c4 screen_color.c4
    stty sane

The last program picks the look: `screen_color.c4`, `screen_shade.c4` or
`screen_ascii.c4`.

| `screen_color.c4` | `screen_shade.c4` | `screen_ascii.c4` |
|---|---|---|
| <img src="images/raycaster/color.gif" width="256"> | <img src="images/raycaster/shade.gif" width="256"> | <img src="images/raycaster/ascii.gif" width="256"> |

The programs as images, one pixel per command:

| Program | Image | Program | Image |
|---|---|---|---|
| `game.c4`<br>1.5 MB → 24 KB | <img src="images/raycaster/game.png" width="50" height="50"> | `unpack.c4`<br>187 KB → 2.6 KB | <img src="images/raycaster/unpack.png" width="50" height="50"> |
| `fan.c4`<br>14 KB → 618 B | <img src="images/raycaster/fan.png" width="50" height="50"> | `rays.c4`<br>1.8 MB → 40 KB | <img src="images/raycaster/rays.png" width="50" height="50"> |
| `screen_color.c4`<br>38 KB → 1.5 KB | <img src="images/raycaster/screen_color.png" width="50" height="50"> | `screen_shade.c4`<br>34 KB → 1.4 KB | <img src="images/raycaster/screen_shade.png" width="50" height="50"> |
| `screen_ascii.c4`<br>34 KB → 1.4 KB | <img src="images/raycaster/screen_ascii.png" width="50" height="50"> | | |

## Sample Program: 3D Shooter
The programs in `shooter3d/` add three drones to the maze. Tap `w` and `s`
to step, `a` and `d` to turn and `f` to fire at the drone in the middle of
the screen. A drone that can see you counts your steps: on the third its
eye grows (and turns yellow in colour), and on the fourth it hits you unless
you shoot it first. Turning and firing are safe, and leaving its sight
resets the count. Shoot all three to win. It takes about a fifth of a second
per key with a native build. Press Ctrl+C to quit:

    stty -icanon -echo
    ./c4 game.c4 | ./c4 unpack.c4 | ./c4 prep.c4 | ./c4 proj1.c4 | ./c4 proj2.c4 | ./c4 proj3.c4 | ./c4 fan.c4 | ./c4 rays.c4 | ./c4 shot.c4 | ./c4 danger.c4 | ./c4 spr1.c4 | ./c4 spr2.c4 | ./c4 spr3.c4 | ./c4 screen_color.c4
    stty sane

As in the maze, the last program picks the look.

| | Winning | Losing |
|---|---|---|
| `screen_color.c4` | <img src="images/shooter3d/win_color.gif" width="256"> | <img src="images/shooter3d/lose_color.gif" width="256"> |
| `screen_shade.c4` | <img src="images/shooter3d/win_shade.gif" width="256"> | <img src="images/shooter3d/lose_shade.gif" width="256"> |
| `screen_ascii.c4` | <img src="images/shooter3d/win_ascii.gif" width="256"> | <img src="images/shooter3d/lose_ascii.gif" width="256"> |

The programs as images, one pixel per command:

| Program | Image | Program | Image |
|---|---|---|---|
| `game.c4`<br>1.5 MB → 24 KB | <img src="images/shooter3d/game.png" width="50" height="50"> | `unpack.c4`<br>189 KB → 2.6 KB | <img src="images/shooter3d/unpack.png" width="50" height="50"> |
| `prep.c4`<br>12 KB → 537 B | <img src="images/shooter3d/prep.png" width="50" height="50"> | `proj1.c4`<br>538 KB → 14 KB | <img src="images/shooter3d/proj1.png" width="50" height="50"> |
| `proj2.c4`<br>538 KB → 14 KB | <img src="images/shooter3d/proj2.png" width="50" height="50"> | `proj3.c4`<br>538 KB → 14 KB | <img src="images/shooter3d/proj3.png" width="50" height="50"> |
| `fan.c4`<br>19 KB → 790 B | <img src="images/shooter3d/fan.png" width="50" height="50"> | `rays.c4`<br>1.8 MB → 39 KB | <img src="images/shooter3d/rays.png" width="50" height="50"> |
| `shot.c4`<br>90 KB → 2.1 KB | <img src="images/shooter3d/shot.png" width="50" height="50"> | `danger.c4`<br>1.2 MB → 23 KB | <img src="images/shooter3d/danger.png" width="50" height="50"> |
| `spr1.c4`<br>52 KB → 2.1 KB | <img src="images/shooter3d/spr1.png" width="50" height="50"> | `spr2.c4`<br>48 KB → 2.1 KB | <img src="images/shooter3d/spr2.png" width="50" height="50"> |
| `spr3.c4`<br>46 KB → 2.0 KB | <img src="images/shooter3d/spr3.png" width="50" height="50"> | `screen_color.c4`<br>102 KB → 3.9 KB | <img src="images/shooter3d/screen_color.png" width="50" height="50"> |
| `screen_shade.c4`<br>89 KB → 3.2 KB | <img src="images/shooter3d/screen_shade.png" width="50" height="50"> | `screen_ascii.c4`<br>74 KB → 2.9 KB | <img src="images/shooter3d/screen_ascii.png" width="50" height="50"> |

## Properties of C4
**Number of counters:** three counters are enough for Turing completeness, and
two are not. Both results are proved in Lean ([lean/counters](lean/counters)).

- With three or more counters, every two-counter Minsky machine compiles to a
  C4 program that halts exactly when the machine does. One counter holds the
  machine's state and both registers as (L+1)·2^a·3^b + q, and a Collatz-style
  table built from
  [Ørjan Johansen's 3-cell BF construction](https://esolangs.org/wiki/Collatz_function)
  steps it. [Holzer and Kutrib](https://doi.org/10.1007/978-3-540-31834-7_19)
  showed in 2004 that three registers suffice for WHILE programs.
- With two counters, halting is decidable for balanced programs without I/O,
  from any starting values. The decision procedure finds either a run that
  halts or a certificate that the program loops forever. It works because a
  loop only exits when its counter is 0, so after every exit just one counter
  carries information. I couldn't find a published proof of this. People on
  the esolangs wiki have asked about it since 2005
  ([Talk:Brainfuck](https://esolangs.org/wiki/Talk:Brainfuck),
  [Talk:Brainpocalypse](https://esolangs.org/wiki/Talk:Brainpocalypse)).
  The two-counter busy beaver is computable, and that is proved in Lean too.

The proofs use only Lean's standard axioms, and they also pass `leanchecker`
and nanoda, an independent kernel. I couldn't find an earlier mechanised proof
of either result. The argument, the review and the tests are in
[docs/turing_completeness.md](docs/turing_completeness.md).

**Computable functions with two counters:** you can divide x by 2 and
get the quotient, but you can't get the remainder. Start with (x, 0)
and choose in advance whether to read the current counter or the other
one when the program stops. We only consider balanced programs without
I/O that halt for every x.

For all sufficiently large x, the answer f(x) is either constant or
satisfies f(x + k) = f(x) + d for some fixed positive integers k and d.
So if the answer is always 0 or 1, it eventually stays the same.
This rules out parity, which changes every time x increases by 1.
Both programs below leave the answer in the other counter. These results are
proved in Lean ([docs/two_counter_functions.md](docs/two_counter_functions.md)).

| Function | Two-counter program |
|---|---|
| 2x | `[->++>]` |
| x div 2 | `-[-->+>]` |
| x mod 2 | Impossible |
| 1 if x is prime, 0 otherwise | Impossible |
| x², 2^x | Impossible |
| ⌊√x⌋, ⌊log₂ x⌋ | Impossible |
| gcd(x, y), starting with (x, y) | Impossible |

**Running time with two counters:** take any fixed, balanced program without I/O.
If it halts from (x, y), it does so in O((x + y + 1)²) steps.
Neither counter grows beyond O(x + y + 1). The quadratic bound is tight.
From (n, 0), `[-[->+>]>]` takes exactly 3n² + n + 1 steps and leaves
both counters at 0. The bounds and the exact step count are proved in
Lean ([docs/two_counter_functions.md](docs/two_counter_functions.md)).

**Loop nesting:** with three or four counters, two levels of nested loops
are enough for Turing completeness. If no loop is inside another, halting
is decidable for balanced programs without I/O, regardless of the number
of counters. Both results are proved in Lean
([docs/loop_depth.md](docs/loop_depth.md)).

| Counters | No loops | Depth ≤ 1 | Depth ≤ 2 | Any depth |
|---|---|---|---|---|
| 1 or 2 | Always halts | Decidable | Decidable | Decidable |
| 3 or 4 | Always halts | Decidable | Universal | Universal |

**Loop guards with two counters:** `[P]` runs P while the current counter is nonzero. Suppose
we add `(P)`, which runs P while the current counter is zero. With either
kind of loop alone, halting on two counters is decidable for balanced
programs without I/O. With both, two counters are enough for Turing
completeness. These results are proved in Lean
([docs/loop_guards.md](docs/loop_guards.md)).

| Constructs allowed | Halting problem | Turing complete? |
|---|---|---|
| `[ ]` alone | Decidable | No |
| `( )` alone | Decidable | No |
| `[ ]` and `( )` | Undecidable | Yes |
| `[ ]` and `if zero` without `else` | Undecidable | Yes |

**Jumps instead of loops:** suppose we keep `+`, `-` and `>` and replace
both brackets with `@n`, a jump to instruction n (counting from 0).
Every jump uses the same condition and leaves the counters alone.
On any finite ring, halting is decidable if all jumps are unconditional
or if the program contains only one jump instruction. The table allows
any number of jumps of the same kind.
These results are proved in Lean
([docs/goto.md](docs/goto.md)).

| Jump when | 1 counter | 2 counters | 3 counters |
|---|---|---|---|
| Always | Decidable | Decidable | Decidable |
| Current counter is zero | Decidable | Decidable | Universal |
| Current counter is nonzero | Decidable | Universal | Universal |

With two counters, a jump on zero always lands with the counters at
`(0, y)`, current counter first. A jump on nonzero can carry both x and y
by storing `(x + 1, y)`. Since x + 1 is always positive, the program can
also jump unconditionally without losing either value.

**Computed jumps:** suppose we keep `+`, `-` and `>` and replace both
brackets with `@`, which jumps to the instruction numbered by the
current counter, counting from 0. What happens if the address is
outside the program? In both variants, falling off the end halts.

| Out-of-range jump | 1 counter | 2 counters |
|---|---|---|
| Halt | Decidable | Decidable |
| Wrap modulo the program length | Decidable | Universal |

If an out-of-range jump halts, halting is decidable on any finite ring.
For every halting run, the program length and the number of counters
alone give an upper bound on the running time.

If it wraps, two counters suffice to simulate a Minsky machine, even
when both start at 0. In a program of length `L`, each counter can
hold both an unbounded register value `x` and a jump address `a` as
`xL + a`. Together the two counters hold two unbounded register values
and two bounded remainders. The program can use `a` as a virtual counter,
counting it down to zero without changing `x`. On two counters,
`>>` is a no-op, so it can be used as padding for jump destinations.
Since `-` stops at zero, `-@` on `xL` jumps to the first instruction if
`x` is zero and the last otherwise.

These results are proved in Lean
([docs/computed_jumps.md](docs/computed_jumps.md) and
[docs/modulo_jumps.md](docs/modulo_jumps.md)).

**Busy beaver:** BB(n) is the most steps a halting program with n commands can
take (no I/O, matched brackets, all counters starting at 0). Values up to
n = 17 are proved in Lean ([docs/busy_beaver_proofs.md](docs/busy_beaver_proofs.md)). For 18
only a lower bound is known. How they were found is in [docs/busy_beaver.md](docs/busy_beaver.md).

| n | 1–4 | 5 | 10 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|
| BB(n) | n | 8 | 30 | 42 | 101 | 266 | 279 | 1,633 | 18,796 | ≥ 433,988,378,195,796 |

The size-18 champion, `++[>++[->+++>-]>>]`, grows a counter by about 3/2
per round until a remainder check fails, like the Collatz problem. Its run
is too long to simulate, but Lean proves its step count by jumping over the
inner loop. 16 programs of size 18 are still unresolved.

**Shortest programs:** starting with x in r1 (and y in r2), these are the
shortest programs that leave the answer in a counter. Every shorter program
was ruled out by an exhaustive search: on some input from 0 to 9 (0 to 4
for x and y), it halts with a wrong answer or provably never halts.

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

See [Research directions](docs/research_directions.md) for open questions
about C4 and its variants.
