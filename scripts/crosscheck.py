"""Cross-check `mcsp2cnf` against brute-force circuit enumeration.

For every n-input function and every s in 1..S, checks that the CNF printed by
`lake exe mcsp2cnf` is satisfiable (via PySAT) exactly when brute force finds a
circuit with s fan-in-2 gates (output = last gate) computing the function.

Usage: python3 scripts/crosscheck.py N S [--sym]   (needs `pip install python-sat`)
"""
import itertools, subprocess, sys
from pysat.solvers import Cadical153

N, S = int(sys.argv[1]), int(sys.argv[2])
SYM = ["--sym"] if "--sym" in sys.argv[3:] else []
ROWS = 1 << N
MASK = (1 << ROWS) - 1
inputs = [sum(((t >> j) & 1) << t for t in range(ROWS)) for j in range(N)]

def apply(op, a, b):
    # op is a 4-bit table: bit (2*x + y) is op(x, y)
    r = 0
    if op & 1: r |= ~a & ~b
    if op & 2: r |= ~a & b
    if op & 4: r |= a & ~b
    if op & 8: r |= a & b
    return r & MASK

def brute(s):
    """Truth tables (as ints) computable with exactly s gates, output = last gate."""
    out = set()
    def go(nodes, left):
        if left == 0:
            out.add(nodes[-1]); return
        for k in range(len(nodes)):
            for j in range(k):
                for op in range(16):
                    go(nodes + [apply(op, nodes[j], nodes[k])], left - 1)
    go(list(inputs), s)
    return out

def sat(table_str, s):
    cnf = subprocess.run([".lake/build/bin/mcsp2cnf", *SYM, table_str, str(s)],
                         capture_output=True, text=True, check=True).stdout
    clauses = [list(map(int, l.split()))[:-1] for l in cnf.splitlines()
               if l and l[0] not in "cp"]
    with Cadical153(bootstrap_with=clauses) as solver:
        return solver.solve()

for s in range(1, S + 1):
    reach = brute(s)
    bad = 0
    for f in range(1 << ROWS):
        table = "".join("1" if (f >> t) & 1 else "0" for t in range(ROWS))
        if sat(table, s) != (f in reach):
            bad += 1
            print("MISMATCH", table, s)
    print(f"n={N} s={s}: {len(reach)} of {1 << ROWS} functions have a {s}-gate circuit; "
          f"{bad} mismatches")
