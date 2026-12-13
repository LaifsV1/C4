"""Write the Lean proof of IsBB n B, split into chunks that build in parallel.

    python3 tools/gen_chunks.py <n> <B> <program> <levels>

run from lean/. It writes C4/Results<n>.lean and C4/BB<n>/*.lean. The proof uses
bbUpper_of_checkNF, so it needs C4/Results<n-1>.lean with the theorem bb<n-1>.
The tree of programs starting with `+` is split <levels> commands deep; each leaf
is one chunk, and the inner nodes are joined in Results<n>.lean. The committed
files were made with:

    python3 tools/gen_chunks.py 14 266 '+[>++>+[->]>>]' 2
    python3 tools/gen_chunks.py 15 279 '+[>++>+[->]->>]' 3
    python3 tools/gen_chunks.py 16 1633 '+[>++++>+[->]>>]' 3
    python3 tools/gen_chunks.py 17 18796 '++>+[[->]>+++++>]' 3
"""
import os
import sys

n, B, champ, levels = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
F = f"checkProg3 {B} 8 100000"
PRE = "prefixNH3 8 100000"
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
d = os.path.join(root, "C4", f"BB{n}")
os.makedirs(d, exist_ok=True)
for f in os.listdir(d):
    os.remove(os.path.join(d, f))


def children(m, dd, acc):
    """Programs grow at the front: m commands left to add, dd open `]` to match."""
    out = [(m - 1, dd, ["I"] + acc), (m - 1, dd, ["D"] + acc),
           (m - 1, dd, ["N"] + acc), (m - 1, dd + 1, ["T"] + acc)]
    if dd != 0:
        out.append((m - 1, dd - 1, ["J"] + acc))
    return out


def lst(acc):
    return "[" + ", ".join(acc) + "]"


def name(acc):
    return "c_" + "".join(acc)


leaves, inner = [], []


def rec(m, dd, acc, lev):
    if m < dd:  # no balanced completion
        return
    if lev == levels:
        leaves.append((m, dd, acc))
        return
    inner.append((m, dd, acc))
    for ch in children(m, dd, acc):
        rec(*ch, lev + 1)


rec(n - 1, 0, ["I"], 0)

for (m, dd, acc) in leaves:
    with open(os.path.join(d, f"{name(acc)}.lean"), "w") as out:
        out.write(f"""import C4.Check
set_option maxHeartbeats 0
namespace C4.BB{n}
open Cmd
theorem {name(acc)} : allProgsS ({F}) ({PRE}) {m} {dd} {lst(acc)} = true := by native_decide
end C4.BB{n}
""")

innerset = {tuple(a) for (_, _, a) in inner}
lines = (["import C4.Check", f"import C4.Results{n - 1}"]
         + [f"import C4.BB{n}.{name(a)}" for (_, _, a) in leaves]
         + ["", "set_option maxHeartbeats 0", "namespace C4", f"open Cmd BB{n}", ""])
for (m, dd, acc) in reversed(inner):
    kids = [f"bb{n}_{name(a)}" if tuple(a) in innerset else name(a)
            for (mm, d2, a) in children(m, dd, acc) if mm >= d2]
    lines.append(f"theorem bb{n}_{name(acc)} : allProgsS ({F}) ({PRE}) {m} {dd} {lst(acc)} = true :=\n"
                 f"  allProgsS_of_children (by decide) (by simp [{', '.join(kids)}])")
lines.append(f"""
theorem bb{n} : IsBB {n} {B} :=
  ⟨bbUpper_of_checkNF (n := {n - 1}) bb{n - 1}.1 (by decide) bb{n}_c_I,
   parse "{champ}", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100000) (by native_decide)⟩

end C4""")
with open(os.path.join(root, "C4", f"Results{n}.lean"), "w") as out:
    out.write("\n".join(lines) + "\n")
print(len(leaves), "chunks")
