#!/usr/bin/env python3
"""Exact circuit size runs: solve "is there a circuit with at most s gates for f?" for a range of s,
time each solver call, and certify the answers.

    scripts/exact_runs.py [--no-sym] [--timeout SEC] [--keep] [--jobs J] NAME TABLE S [S ...]

For each s:
  * `mcsp2cnf [--sym] TABLE s` prints the verified encoding (see README).
  * CaDiCaL solves it, writing an LRAT proof.
  * SAT: the circuit is decoded from the model and re-evaluated here on all 2^n rows (an
    independent check of the upper bound; the encoding is also proved correct in Lean).
  * UNSAT: the proof is checked by cake_lpr and by Lean's verified checker (`mcsp2cnf check`).
One JSON line per (function, s) is appended to results/runs.jsonl.

Environment: CADICAL, CAKE_LPR (defaults: cadical, cake_lpr on PATH), OUT (scratch dir for CNF and
proof files, default ./out). Proofs are deleted after checking unless --keep is given; their size
and SHA-256 are recorded.
"""
import argparse, hashlib, json, os, platform, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin", "mcsp2cnf")
CADICAL = os.environ.get("CADICAL", "cadical")
CAKE = os.environ.get("CAKE_LPR", "cake_lpr")
OUT = os.environ.get("OUT", "out")
RESULTS = os.path.join(ROOT, "results", "runs.jsonl")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def decode(model, n, s):
    """Read the circuit off a model, using the numbering `MetaComplexity.rank`."""
    N = 2 ** n
    true = set(v for v in model if v > 0)
    gates = []
    for i in range(s):
        op = [(1 + N * s + 4 * i + ab) in true for ab in range(4)]  # index 2a+b
        sel = None
        for k in range(n + i):
            for j in range(k):
                if (1 + N * s + 4 * s + (n + s) * ((n + s) * i + j) + k) in true:
                    sel = (j, k)
                    break
            if sel:
                break
        gates.append((sel, "".join("1" if b else "0" for b in op)))
    return gates


def evaluate(gates, n, t):
    vals = [(t >> j) & 1 for j in range(n)]
    for (j, k), op in gates:
        vals.append(int(op[2 * vals[j] + vals[k]]))
    return vals[-1]


def run_one(name, table, s, sym, timeout, keep):
    n = (len(table) - 1).bit_length()
    tag = f"{name}_{table}_s{s}{'_sym' if sym else ''}"
    cnf, proof = os.path.join(OUT, tag + ".cnf"), os.path.join(OUT, tag + ".lrat")
    with open(cnf, "w") as fh:
        subprocess.run([BIN] + (["--sym"] if sym else []) + [table, str(s)], stdout=fh, check=True)
    with open(cnf) as fh:
        fh.readline()
        nv, nc = map(int, fh.readline().split()[2:4])
    rec = dict(name=name, table=table, n=n, s=s, sym=sym, vars=nv, clauses=nc,
               solver=subprocess.run([CADICAL, "--version"], capture_output=True, text=True).stdout.strip(),
               host=platform.node(), started=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    t0 = time.time()
    try:
        # --modelalllits: CaDiCaL 3 otherwise leaves some variables out of the printed model.
        p = subprocess.run(["nice", "-n", "15", CADICAL, "-q", "--modelalllits=true", "--lrat",
                            "--binary=false", cnf, proof],
                           capture_output=True, text=True, timeout=timeout)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        rc = None
    rec["solve_sec"] = round(time.time() - t0, 3)
    if rc == 10:
        model = [int(x) for line in p.stdout.splitlines() if line.startswith("v")
                 for x in line[1:].split()]
        true = set(v for v in model if v > 0)
        with open(cnf) as fh:
            clauses = [[int(x) for x in line.split()[:-1]] for line in fh if line[0] not in "cp"]
        model_ok = all(any((l > 0) == (abs(l) in true) for l in c) for c in clauses)
        gates = decode(model, n, s)
        ok = (model_ok and all(g[0] is not None for g in gates)
              and all(evaluate(gates, n, t) == int(table[t]) for t in range(2 ** n)))
        rec.update(result="SAT", circuit=[[list(g[0]) if g[0] else None, g[1]] for g in gates],
                   model_checked=model_ok, circuit_checked=ok)
        if not ok:
            rec["result"] = "SAT_DECODE_FAILED"
    elif rc == 20:
        rec.update(result="UNSAT", proof_bytes=os.path.getsize(proof), proof_sha256=sha256(proof))
        t1 = time.time()
        c = subprocess.run(["nice", "-n", "15", CAKE, cnf, proof], capture_output=True, text=True)
        rec["cake_lpr"] = "s VERIFIED UNSAT" in c.stdout
        rec["cake_sec"] = round(time.time() - t1, 3)
        t1 = time.time()
        c = subprocess.run(["nice", "-n", "15", BIN, "check"] + (["--sym"] if sym else []) + [table, str(s), proof],
                           capture_output=True, text=True)
        rec["lean_check"] = c.stdout.startswith("VERIFIED")
        rec["lean_sec"] = round(time.time() - t1, 3)
    elif rc is None:
        rec["result"] = "TIMEOUT"
    else:
        rec["result"] = f"ERROR rc={rc}"
    if not keep:
        for f in (cnf, proof):
            if os.path.exists(f):
                os.remove(f)
    os.makedirs(os.path.dirname(RESULTS), exist_ok=True)
    with open(RESULTS, "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    print(f"{name} s={s}: {rec['result']} in {rec['solve_sec']}s"
          + (f", certified={rec['cake_lpr'] and rec['lean_check']}" if rec.get("result") == "UNSAT" else ""),
          flush=True)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-sym", action="store_true")
    ap.add_argument("--timeout", type=float, default=None)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("name")
    ap.add_argument("table")
    ap.add_argument("s", type=int, nargs="+")
    a = ap.parse_args()
    if not re.fullmatch(r"[01]+", a.table) or len(a.table) & (len(a.table) - 1):
        sys.exit("bad truth table")
    os.makedirs(OUT, exist_ok=True)
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(lambda s: run_one(a.name, a.table, s, not a.no_sym, a.timeout, a.keep), a.s))


if __name__ == "__main__":
    main()
