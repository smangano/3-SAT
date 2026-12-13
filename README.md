# 3-SAT: meta-complexity in Lean

A Lean 4 formalization of the **Minimum Circuit Size Problem (MCSP)** and a
**machine-checked reduction from MCSP to SAT**, plus a tool that prints that reduction as
DIMACS so it can be handed to any SAT solver.

## What is proved

All theorems compile with no `sorry` and depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

| Theorem | File | Statement |
|---|---|---|
| `mcsp_iff_satisfiable_encode` | `MetaComplexity/MCSP.lean` | For `n ≥ 2`, `s ≥ 1`: `f` has a circuit with at most `s` gates ⇔ `encode n s f` is satisfiable |
| `encode_satisfiable_iff` | `MetaComplexity/Encoding.lean` | `encode n s f` is satisfiable ⇔ some normal circuit with exactly `s` gates computes `f` at its last gate |
| `encode_length_le`, `encodeRaw_width_le` | `MetaComplexity/Size.lean` | at most `s + 8 s (n+s)² 2ⁿ + 2ⁿ` clauses of width at most `5 + (n+s)²` |
| `CNF.satisfiable_simplify` | `MetaComplexity/CNF.lean` | removing constant literals preserves satisfiability |
| `dimacsSatisfiable_iff` | `MetaComplexity/Dimacs.lean` | the integer clauses `mcsp2cnf` prints are satisfiable ⇔ `MCSP n f s` |
| `not_mcsp_of_lrat_check` | `MetaComplexity/Dimacs.lean` | if Lean's verified LRAT checker accepts a proof for the encoding, then `¬ MCSP n f s` |
| `Examples.maj3_size` | `MetaComplexity/Examples.lean` | 3-input majority has circuit size exactly 4 (uses `native_decide`) |

**Model.** Circuits are fan-in-2 over the full binary basis (any of the 16 two-input functions
per gate); size is the number of gates; the output may be any node. This is the model of exact
circuit-complexity work such as Kojevnikov–Kulikov–Yaroslavtsev (SAT 2009), whose encoding
`encode` follows: variables for each gate's value on each truth-table row, its gate function,
and its choice of inputs.

**Why this and not "MCSP ∈ NP" directly.** [cslib-frontier](https://github.com/cslib-community/cslib-frontier)
already proves `Cslib.MCSP.mem_NP` against a multi-tape Turing machine model, and both directions
of Liu–Pass. This repository instead verifies the concrete SAT encoding used in practice, so solver
results on it are statements about circuit size.

**Simplifications.** The reduction is stated as a Lean function with a proved size bound; its
running time is not measured in a machine model (that is what cslib-frontier's framework is for).
The variable numbering is verified; only printing integers as text in `Main.lean` is not. `n ≥ 2` is needed because normal gates read two distinct nodes.

## Using the encoder

```sh
lake build
.lake/build/bin/mcsp2cnf 00010111 4 > maj3_s4.cnf   # 3-input majority, 4 gates
```

The truth table has `2ⁿ` characters; character `t` is `f(t)`, where input `x_j` is bit `j` of `t`.

`scripts/crosscheck.py N S` compares solver answers (PySAT) with brute-force circuit
enumeration for every `N`-input function and `s ≤ S`. It agrees on all 2- and 3-input
functions for `s ≤ 3`; it also confirms MAJ₃ needs 4 gates and XOR₄ needs 3.

## Certified lower bounds

```sh
scripts/certify.sh 00010111 3     # MAJ3 has no 3-gate circuit
```

CaDiCaL writes an LRAT proof of unsatisfiability, which is then checked by two independent
verified checkers: [cake_lpr](https://github.com/tanyongkiam/cake_lpr) (verified in HOL4 and
compiled by CakeML) and Lean's own LRAT checker (`mcsp2cnf check`, sound by
`Std.Tactic.BVDecide.LRAT.check_sound`). A proof can also be embedded in a Lean file to make the
bound a theorem, as in `MetaComplexity/Examples.lean`.

## Building

Lean `v4.36.0` (see `lean-toolchain`), no dependencies beyond Lean core.
