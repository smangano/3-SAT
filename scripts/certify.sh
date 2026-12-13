#!/usr/bin/env bash
# Certify a circuit-size lower bound: no circuit with at most S gates computes TABLE.
#
#   scripts/certify.sh [--sym] TABLE S
#
# 1. `mcsp2cnf` prints the verified encoding (MetaComplexity.toDimacs).
# 2. CaDiCaL solves it and, if UNSAT, writes an LRAT proof.
# 3. The proof is checked twice: by cake_lpr (verified in HOL4/CakeML down to machine code)
#    and by Lean's verified LRAT checker (`mcsp2cnf check`, see MetaComplexity.not_mcsp_of_lrat_check).
#
# Needs CADICAL and CAKE_LPR on PATH or in the environment (defaults: cadical, cake_lpr).
set -euo pipefail
SYM=""; if [ "${1:-}" = "--sym" ]; then SYM="--sym"; shift; fi
TABLE=$1; S=$2
CADICAL=${CADICAL:-cadical}; CAKE_LPR=${CAKE_LPR:-cake_lpr}
BIN=$(dirname "$0")/../.lake/build/bin/mcsp2cnf
OUT=${OUT:-out}; mkdir -p "$OUT"
TAG="${TABLE}_s${S}${SYM:+_sym}"
CNF="$OUT/$TAG.cnf"; PROOF="$OUT/$TAG.lrat"
"$BIN" $SYM "$TABLE" "$S" > "$CNF"
set +e
"$CADICAL" -q --lrat --binary=false "$CNF" "$PROOF" > "$OUT/$TAG.log"
RC=$?
set -e
if [ $RC -eq 10 ]; then echo "SAT: a circuit with $S gates exists"; exit 10; fi
if [ $RC -ne 20 ]; then echo "solver failed (exit $RC)"; exit 1; fi
echo "UNSAT; proof $(wc -c < "$PROOF") bytes"
"$CAKE_LPR" "$CNF" "$PROOF"
"$BIN" check $SYM "$TABLE" "$S" "$PROOF"
