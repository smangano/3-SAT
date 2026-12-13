#!/usr/bin/env python3
"""Find the exact circuit size of every symmetric 5-input function (up to negating the output and
negating all inputs, which don't change circuit size over the full binary basis).

    scripts/sym5_sweep.py [--timeout SEC] [--jobs J] [--max-s S]

For each class, s goes up from 1: every UNSAT answer is LRAT-certified and every SAT answer is
decoded and re-checked (see exact_runs.py); the first SAT s is the exact size. A function whose
search times out is left with only the certified lower bound. Results go to results/runs.jsonl.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from exact_runs import run_one

N = 5


def classes():
    seen, out = set(), []
    for m in range(2 ** (N + 1)):
        v = format(m, f"0{N + 1}b")
        variants = set()
        for w in (v, v[::-1]):
            for u in (w, "".join("1" if c == "0" else "0" for c in w)):
                variants.add(u)
        rep = min(variants)
        if rep in seen or len(set(v)) == 1:
            continue
        seen.add(rep)
        out.append(rep)
    return out


def table(v):
    return "".join(v[bin(t).count("1")] for t in range(2 ** N))


def sweep(v, timeout, max_s, start=1, until_sat=False):
    name = f"sym5_{v}"
    for s in range(start, max_s + 1):
        r = run_one(name, table(v), s, True, timeout, False)
        if r["result"] == "TIMEOUT" and until_sat:
            continue
        if r["result"] != "UNSAT":
            return v, s, r["result"]
    return v, max_s, "MAX_S"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=float, default=1800)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--max-s", type=int, default=12)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--start", type=int, default=1, help="first s to try")
    ap.add_argument("--until-sat", action="store_true",
                    help="after a timeout, keep going up (for upper bounds)")
    a = ap.parse_args()
    cs = a.only or classes()
    with ThreadPoolExecutor(a.jobs) as ex:
        for v, s, res in ex.map(lambda v: sweep(v, a.timeout, a.max_s, a.start, a.until_sat), cs):
            print(f"DONE {v}: {res} at s={s}", flush=True)


if __name__ == "__main__":
    main()
