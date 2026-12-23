"""Differential checks against direct two-counter execution."""
import re
import unittest

from modulo_jump import DATA, K, R, compile_machine, layout


def check(program, steps):
    code = compile_machine(program)
    m, w, _ = layout(len(program))
    assert len(code) == (m*w if program else 0)
    # Fuse adjacent identical arithmetic/turn instructions only.
    runs = {match.start(): (match[0][0], match.end())
            for match in re.finditer(r"\++|-+|>+|@", code)}
    def read(i):
        if i not in runs:
            j = i+1
            while j not in runs and j < len(code):
                j += 1
            runs[i] = code[i], j
        return runs[i]

    ip = ptr = pc = 0
    cells = [0]*K
    regs = [0, 0]
    seen = 0
    for _ in range((steps+2)*30*m):
        if ip == len(code):
            assert pc >= len(program) and seen == steps
            return
        if ptr == R and ip % w == 0 and ip >= 16*w and (ip//w-16) % 3 == 0 and ip//w != m-1:
            assert ip//w == 16+3*pc
            assert [cells[x] for x in DATA] == [v*len(code) for v in regs]
            if seen == steps:
                return
            op, r, q, *z = program[pc]
            if op == "inc":
                regs[r] += 1
                pc = q
            elif regs[r]:
                regs[r] -= 1
                pc = q
            else:
                pc = z[0]
            seen += 1
        op, end = read(ip)
        n = end-ip
        if op == "+":
            cells[ptr] += n
        elif op == "-":
            cells[ptr] = max(0, cells[ptr]-n)
        elif op == ">":
            ptr = (ptr+n) % K
        else:
            assert op == "@"
            end = cells[ptr] % len(code)
        ip = end
    raise AssertionError("simulation exceeded test budget")


class CompilerTests(unittest.TestCase):
    def test_empty(self):
        check([], 0)

    def test_both_registers(self):
        check([("inc", 0, 1), ("inc", 1, 2), ("dec", 0, 3, 99),
               ("dec", 1, 4, 99), ("dec", 0, 0, 5), ("dec", 1, 0, 99)], 6)

    def test_inc_halt(self):
        check([("inc", 0, 1)], 1)

    def test_wrap(self):
        check([("inc", 1, 0)], 8)

    def test_backward(self):
        check([("inc", 0, 1), ("inc", 0, 2), ("dec", 0, 2, 0)], 16)


if __name__ == "__main__":
    unittest.main()
