#!/usr/bin/env python3
"""Search for a circuit with s gates (upper bound) for a 5-input symmetric function.

    timeout SECS python3 scripts/upper_search.py VEC S 100000

VEC is the value vector v0..v5. Prints one JSON line; a SAT model is decoded and re-evaluated on
all 32 rows. Used for results/upper_cloud.jsonl, where each run had a wall-clock limit enforced
by `timeout` (900 s for s=10 and s=11, 1200 s for s=9); a killed run is recorded as TIMEOUT.
"""
import os, sys, json, subprocess, time, threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_runs import decode, evaluate
from pysat.formula import CNF
from pysat.solvers import Cadical153
BIN=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'.lake','build','bin','mcsp2cnf')
v, s, tlim = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
table="".join(v[bin(t).count("1")] for t in range(32))
cnf=CNF(from_string=subprocess.run([BIN,'--sym',table,str(s)],capture_output=True,text=True,check=True).stdout)
t0=time.time()
with Cadical153(bootstrap_with=cnf.clauses) as S:
    timer=threading.Timer(tlim, S.interrupt); timer.start()
    r=S.solve_limited(expect_interrupt=True); timer.cancel()
    dt=time.time()-t0
    rec=dict(vec=v,table=table,s=s,secs=round(dt,1))
    if r is True:
        g=decode(S.get_model(),5,s)
        ok=all(evaluate(g,5,t)==int(table[t]) for t in range(32))
        rec.update(result="SAT",verified=ok,circuit=g)
    elif r is False: rec.update(result="UNSAT")
    else: rec.update(result="TIMEOUT")
print(json.dumps(rec),flush=True)
