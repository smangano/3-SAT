#!/usr/bin/env python3
"""Print the truth table of a symmetric n-input function: symtable.py N V, where V is the value
vector v_0 ... v_N as a 0/1 string and f(x) = v_{|x|}."""
import sys
n, v = int(sys.argv[1]), sys.argv[2]
assert len(v) == n + 1
print("".join(v[bin(t).count("1")] for t in range(2 ** n)))
