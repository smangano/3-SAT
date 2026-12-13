# Exact circuit sizes of 5-input functions

Fan-in-2 circuits over the full binary basis; size = number of gates. A lower bound `L` means
the encoding with `s = L - 1` is UNSAT and its LRAT proof was accepted by **both** cake_lpr and
Lean's verified checker. An upper bound `U` means CaDiCaL found a model at `s = U` whose
circuit was decoded and re-evaluated on all 32 rows (and the model checked against the CNF).

| function | f = 1 when weight in | lower | upper | exact? | published |
|---|---|---|---|---|---|
| sym5_000001 | {5} | 4 | 4 | yes | 4 (n-1, AND) |
| xor5 = sym5_010101 | {1,3,5} | 4 | 4 | yes | 4 (n-1, parity) |
| sym5_011110 | {1,2,3,4} | 7 | 7 | yes |  |
| sym5_001010 | {2,4} | 8 | 8 | yes |  |
| sym5_001100 | {2,3} | 8 | 8 | yes |  |
| maj5 = sym5_000111 | {3,4,5} | 8 | 9 |  | 9 (Knuth via secondary) |
| mod3r1_5 = sym5_010010 | {1,4} | 8 | 9 |  | 9 (Knuth, MOD3 r=1) |
| sym5_000010 | {4} | 8 | ? |  |  |
| sym5_000011 | {4,5} | 8 | ? |  | 10 (Knuth via secondary, THR2) |
| sym5_000100 | {3} | 8 | ? |  | 9 (Knuth via secondary, EXACTLY2) |
| sym5_000101 | {3,5} | 8 | ? |  |  |
| sym5_000110 | {3,4} | 8 | ? |  |  |
| sym5_001001 | {2,5} | 8 | ? |  | 10 (Knuth, MOD3 r=0,2) |
| sym5_001011 | {2,4,5} | 8 | ? |  |  |
| sym5_001101 | {2,3,5} | 8 | ? |  |  |
| sym5_001110 | {2,3,4} | 8 | ? |  |  |
| sym5_010001 | {1,5} | 8 | ? |  |  |
| sym5_010110 | {1,3,4} | 8 | ? |  |  |
| sym5_011001 | {1,2,5} | 8 | ? |  |  |

## Solver time vs s (CaDiCaL, one core, `--sym`, niced, on a loaded machine)

| function | s | result | solve s | proof GB | cake_lpr s | Lean check s |
|---|---|---|---|---|---|---|
| maj5 | 6 | UNSAT | 10 | 0.10 | 3 | 3 |
| maj5 | 7 | UNSAT | 375 | 2.80 | 95 | 99 |
| maj5 | 8 | TIMEOUT | 1800 |  |  |  |
| maj5 | 9 | SAT | 1506 |  |  |  |
| maj5 | 10 | SAT | 248 |  |  |  |
| mod3r1_5 | 6 | UNSAT | 12 | 0.11 | 4 | 4 |
| mod3r1_5 | 7 | UNSAT | 513 | 3.27 | 116 | 115 |
| mod3r1_5 | 8 | TIMEOUT | 1800 |  |  |  |
| mod3r1_5 | 9 | SAT | 138 |  |  |  |
| sym5_000010 | 5 | UNSAT | 1 | 0.01 | 0 | 0 |
| sym5_000010 | 6 | UNSAT | 26 | 0.22 | 7 | 8 |
| sym5_000010 | 7 | UNSAT | 1372 | 7.42 | 276 | 264 |
| sym5_000010 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_000011 | 5 | UNSAT | 1 | 0.01 | 0 | 0 |
| sym5_000011 | 6 | UNSAT | 21 | 0.19 | 6 | 7 |
| sym5_000011 | 7 | UNSAT | 978 | 5.58 | 204 | 201 |
| sym5_000011 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_000100 | 5 | UNSAT | 1 | 0.01 | 0 | 0 |
| sym5_000100 | 6 | UNSAT | 11 | 0.11 | 4 | 4 |
| sym5_000100 | 7 | UNSAT | 636 | 3.86 | 137 | 138 |
| sym5_000100 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_000101 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_000101 | 6 | UNSAT | 13 | 0.13 | 4 | 4 |
| sym5_000101 | 7 | UNSAT | 461 | 3.21 | 109 | 112 |
| sym5_000101 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_000110 | 5 | UNSAT | 1 | 0.01 | 0 | 0 |
| sym5_000110 | 6 | UNSAT | 11 | 0.12 | 4 | 4 |
| sym5_000110 | 7 | UNSAT | 443 | 3.19 | 109 | 112 |
| sym5_000110 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_000111 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_000111 | 6 | UNSAT | 9 | 0.10 | 3 | 3 |
| sym5_000111 | 7 | UNSAT | 360 | 2.80 | 91 | 91 |
| sym5_000111 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_001001 | 5 | UNSAT | 0 | 0.00 | 0 | 0 |
| sym5_001001 | 6 | UNSAT | 7 | 0.08 | 3 | 3 |
| sym5_001001 | 7 | UNSAT | 234 | 1.88 | 61 | 64 |
| sym5_001001 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_001010 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_001010 | 6 | UNSAT | 7 | 0.07 | 2 | 3 |
| sym5_001010 | 7 | UNSAT | 151 | 1.28 | 40 | 43 |
| sym5_001010 | 8 | SAT | 1 |  |  |  |
| sym5_001011 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_001011 | 6 | UNSAT | 6 | 0.06 | 2 | 2 |
| sym5_001011 | 7 | UNSAT | 182 | 1.52 | 48 | 51 |
| sym5_001011 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_001100 | 5 | UNSAT | 0 | 0.00 | 0 | 0 |
| sym5_001100 | 6 | UNSAT | 6 | 0.07 | 2 | 2 |
| sym5_001100 | 7 | UNSAT | 199 | 1.65 | 53 | 55 |
| sym5_001100 | 8 | SAT | 16 |  |  |  |
| sym5_001101 | 5 | UNSAT | 0 | 0.00 | 0 | 0 |
| sym5_001101 | 6 | UNSAT | 8 | 0.08 | 3 | 3 |
| sym5_001101 | 7 | UNSAT | 236 | 1.86 | 60 | 63 |
| sym5_001101 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_001110 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_001110 | 6 | UNSAT | 8 | 0.08 | 3 | 3 |
| sym5_001110 | 7 | UNSAT | 170 | 1.45 | 47 | 48 |
| sym5_001110 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_010001 | 5 | UNSAT | 0 | 0.00 | 0 | 0 |
| sym5_010001 | 6 | UNSAT | 11 | 0.12 | 4 | 4 |
| sym5_010001 | 7 | UNSAT | 452 | 3.01 | 105 | 106 |
| sym5_010001 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_010010 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_010010 | 6 | UNSAT | 11 | 0.11 | 4 | 4 |
| sym5_010010 | 7 | UNSAT | 498 | 3.27 | 115 | 115 |
| sym5_010010 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_010110 | 5 | UNSAT | 0 | 0.01 | 0 | 0 |
| sym5_010110 | 6 | UNSAT | 16 | 0.15 | 5 | 5 |
| sym5_010110 | 7 | UNSAT | 968 | 5.64 | 199 | 194 |
| sym5_010110 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_011001 | 5 | UNSAT | 0 | 0.00 | 0 | 0 |
| sym5_011001 | 6 | UNSAT | 6 | 0.06 | 2 | 2 |
| sym5_011001 | 7 | UNSAT | 259 | 2.01 | 64 | 67 |
| sym5_011001 | 8 | TIMEOUT | 1800 |  |  |  |
| sym5_011110 | 5 | UNSAT | 0 | 0.00 | 0 | 0 |
| sym5_011110 | 6 | UNSAT | 9 | 0.10 | 3 | 3 |
| sym5_011110 | 7 | SAT | 4 |  |  |  |
