#!/usr/bin/env python3
"""Summarize results/runs.jsonl as Markdown: certified bounds per function and solver time vs s.

    scripts/summarize.py > results/SUMMARY.md
"""
import collections, json, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
runs = [json.loads(l) for l in open(os.path.join(ROOT, "results", "runs.jsonl"))]

# maj5 / mod3r1_5 are the same functions as sym5_000111 / sym5_010010; merge by truth table.
by_table = collections.defaultdict(list)
for r in runs:
    by_table[r["table"]].append(r)


def label(rs):
    names = sorted({r["name"] for r in rs}, key=lambda x: (x.startswith("sym5_"), x))
    return " = ".join(names)


# Published exact sizes, keyed by value vector v_0..v_5 of the class representative.
# MOD3: Knuth (TAOCP 4B, answer to 7.2.2.2-480), as quoted by Kulikov, Pechenev, Slezkin,
# arXiv:2102.12579: size(MOD3^{0,1,2}_5) = 10, 9, 10 (r = 0 and r = 2 are the same class here).
# MAJ5, EXACTLY2_5, THR2_5: Knuth's 5-input table as quoted by a third party (secondary source):
# https://github.com/Todd7777/P-vs-NP-Problem/pull/1 .
LITERATURE = {"010010": "9 (Knuth, MOD3 r=1)", "001001": "10 (Knuth, MOD3 r=0,2)",
              "000111": "9 (Knuth via secondary)", "000100": "9 (Knuth via secondary, EXACTLY2)",
              "000011": "10 (Knuth via secondary, THR2)", "010101": "4 (n-1, parity)",
              "000001": "4 (n-1, AND)"}


def vec(table):
    v = {}
    for t, c in enumerate(table):
        v.setdefault(bin(t).count("1"), c)
    w = "".join(v[i] for i in range(6))
    variants = {w, w[::-1]} | {"".join("1" if c == "0" else "0" for c in x) for x in (w, w[::-1])}
    return min(variants)


def onset(table):
    """Hamming weights where a symmetric 5-input function is 1, or None if not symmetric."""
    v = {}
    for t, c in enumerate(table):
        w = bin(t).count("1")
        if v.setdefault(w, c) != c:
            return None
    return "{" + ",".join(str(w) for w in sorted(v) if v[w] == "1") + "}"


print("# Exact circuit sizes of 5-input functions\n")
print("Fan-in-2 circuits over the full binary basis; size = number of gates. A lower bound `L` means")
print("the encoding with `s = L - 1` is UNSAT and its LRAT proof was accepted by **both** cake_lpr and")
print("Lean's verified checker. An upper bound `U` means CaDiCaL found a model at `s = U` whose")
print("circuit was decoded and re-evaluated on all 32 rows (and the model checked against the CNF).\n")
print("| function | f = 1 when weight in | lower | upper | exact? | published |")
print("|---|---|---|---|---|---|")
rows = []
for table, rs in by_table.items():
    lb = max([r["s"] + 1 for r in rs if r["result"] == "UNSAT" and r.get("cake_lpr") and r.get("lean_check")],
             default=1)
    ub = min([r["s"] for r in rs if r["result"] == "SAT" and r.get("circuit_checked")], default=None)
    lit = LITERATURE.get(vec(table), "") if onset(table) else ""
    rows.append((label(rs), onset(table), lb, ub, lit))
for name, on, lb, ub, lit in sorted(rows, key=lambda x: (x[3] or 99, x[2], x[0])):
    print(f"| {name} | {on or '—'} | {lb} | {ub if ub else '?'} | {'yes' if ub == lb else ''} | {lit} |")

print("\n## Solver time vs s (CaDiCaL, one core, `--sym`, niced, on a loaded machine)\n")
print("| function | s | result | solve s | proof GB | cake_lpr s | Lean check s |")
print("|---|---|---|---|---|---|---|")
for r in sorted(runs, key=lambda r: (r["name"], r["s"], r["started"])):
    if r["s"] < 5:
        continue
    gb = f"{r['proof_bytes'] / 1e9:.2f}" if r.get("proof_bytes") else ""
    print(f"| {r['name']} | {r['s']} | {r['result']} | {r['solve_sec']:.0f} | {gb} | "
          f"{r.get('cake_sec', '') and round(r['cake_sec'])} | {r.get('lean_sec', '') and round(r['lean_sec'])} |")
