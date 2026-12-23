"""Research compiler for + - > @, with @ indexing modulo code length.

Source instructions are ("inc", register, next) and ("dec", register,
positive, zero). Registers are 0 and 1. Start with both registers zero.
See docs/modulo_jumps.md for the layout and simulation argument.
"""

K = 20
R, T = 19, 1
DATA = (3, 11)
D = K + 1


def turn(i, j):
    return ">" * ((j - i) % K)


def layout(n):
    blocks = 220 + 3*n
    width = 200*blocks
    return blocks, width, (30 + 3*n)*width + K


def compile_machine(program):
    n = len(program)
    if not n:
        return ""
    blocks, width, init = layout(n)
    length = blocks * width
    pieces = []
    pos = 0

    def emit(at, text):
        nonlocal pos
        assert pos <= at and at + len(text) <= length
        pieces.extend(("+" * (at - pos), text))
        pos = at + len(text)

    # Revisit the prefix from addresses 0, K, ... until cell 10 holds init.
    rounds = 120 + 12*n
    emit(0, ">"*(rounds*K-K//2) + "+"*(width//4) + ">"*(K//2) + "+"*K + "@")
    zero = {}
    for x in DATA:
        zero[x] = pos + 1
        emit(pos, ">>@")
    assert pos < width - 4*D

    # A timer holds base + D*count. At zero, return to its caller's
    # continuation. At positive counts, dispatch via an adjacent constant.
    values = {R: 16*width}
    timers = [(T, R, R, "+")]
    for x in DATA:
        timers.extend([(x+3, T, x, "+"), (x+5, T, x, "-")])
    for j, (timer, dest, _, _) in enumerate(timers):
        base = width + D*(blocks+1)*j
        values[timer] = base
        emit(base, turn(timer, dest) + "@")
        for count in range(1, blocks+1):
            emit(base + D*count, ">@")

    # Each iteration changes the operand by one whole block width.
    for j, (timer, _, operand, op) in enumerate(timers):
        c = timer + 1
        values[c] = (2+2*j)*width
        emit(values[c], turn(c, operand) + op*width +
             turn(operand, timer) + "-"*D + "@")

    for j, x in enumerate(DATA):
        # The zero case advances R by an extra block. Both paths undo
        # the small offset that selected the branch.
        z, p = x+1, x+2
        values[z] = (12+2*j)*width
        emit(values[z], turn(z, x) + "-"*zero[x] + turn(x, T) + "+"*D + "@")
        values[p] = pos
        emit(pos, turn(p, x) + "-"*(zero[x]-1) + turn(x, x+5) + "+"*(blocks*D) + "@")
        assert pos <= (14+2*j)*width

    def target(q):
        if not isinstance(q, int) or q < 0:
            raise ValueError("expected a natural address")
        return 16+3*q if q < n else blocks-1

    def prepare_route(slot, q):
        distance = (target(q) - slot) % blocks or blocks
        return turn(R, T) + "+"*(distance*D)

    for i, ins in enumerate(program):
        slot = target(i)
        if ins[1] not in (0, 1):
            raise ValueError("expected register 0 or 1")
        x = DATA[ins[1]]
        if ins[0] == "inc" and len(ins) == 3:
            emit(slot*width, prepare_route(slot, ins[2])
                 + turn(T, x+3) + "+"*(blocks*D) + "@")
        elif ins[0] == "dec" and len(ins) == 4:
            emit(slot*width, turn(R, T) + "+"*D + turn(T, x) + "-" + "+"*zero[x] + "@")
            emit((slot+1)*width, prepare_route(slot+1, ins[2]) + "@")
            emit((slot+2)*width, prepare_route(slot+2, ins[3]) + "@")
        else:
            raise ValueError("invalid instruction")

    # No jumps in the final block. Reaching it falls off the end.
    emit(init, "".join(">" + "+"*values.get(i, 0) for i in [*range(11, K), *range(10)])
         + turn(9, R) + "@")
    assert pos <= (blocks-1)*width
    emit(length, "")
    return "".join(pieces)
