import MetaComplexity

/-!
# `mcsp2cnf`: print the circuit-existence CNF in DIMACS format

Usage:

* `mcsp2cnf [--sym] <truth table> <s>` prints `toDimacs sym n s f` in DIMACS format.
* `mcsp2cnf check [--sym] <truth table> <s> <proof.lrat>` runs Lean's verified LRAT checker.

`--sym` adds the symmetry-breaking clauses of `MetaComplexity.encodeSym` (proved sound by
`MetaComplexity.mcsp_iff_satisfiable_encodeSym`).

The truth table is a string of `2 ^ n` characters `0`/`1`; character `t` is `f(t)`, where input
`x_j` of row `t` is bit `j` of `t`. The output is `encode n s f` (proved correct in
`MetaComplexity.encode_satisfiable_iff`), numbered by `MetaComplexity.rank`; the integer clauses
are exactly `MetaComplexity.toDimacs sym n s f`, which `MetaComplexity.dimacsSatisfiable_iff` proves
satisfiable iff `f` has a circuit with at most `s` gates (for `n ≥ 2`). Only the conversion of
integers to text below is unverified.

`check` mode accepts iff `LRAT.check` accepts the proof for `toStd sym n s f`, and
`MetaComplexity.not_mcsp_of_lrat_check` proves that this rules out circuits with `s` gates or
fewer. (Here the checker runs as compiled code, so the Lean compiler is trusted as well.)
-/

open MetaComplexity

def parseTable (str : String) : Option (Nat × (Nat → Bool)) := do
  let cs := str.toList
  let n := Nat.log2 cs.length
  if 2 ^ n != cs.length || cs.any (fun c => c != '0' && c != '1') then none
  else some (n, fun t => cs.getD t '0' == '1')

def maxVar (n s : Nat) : Nat := 2 ^ n * s + 4 * s + (n + s) * (n + s) * s

def parseArgs (tt sStr : String) : Except String (Nat × (Nat → Bool) × Nat) :=
  match parseTable tt, sStr.toNat? with
  | some (n, f), some s =>
    if s == 0 then .error "s must be at least 1"
    else if n < 2 then .error "the truth table must have at least 2 inputs (length >= 4)"
    else .ok (n, f, s)
  | _, _ => .error "bad arguments: expected a 0/1 truth table of length 2^n and a number s"

def main (args : List String) : IO UInt32 := do
  let sym := args.contains "--sym"
  let args := args.filter (· != "--sym")
  match args with
  | [tt, sStr] =>
    match parseArgs tt sStr with
    | .error e => IO.eprintln e; return 1
    | .ok (n, f, s) =>
      let F := toDimacs sym n s f
      let out ← IO.getStdout
      out.putStrLn s!"c mcsp2cnf n={n} s={s} sym={sym} table={tt}"
      out.putStrLn s!"p cnf {maxVar n s} {F.length}"
      for c in F do
        out.putStrLn (" ".intercalate ((c ++ [0]).map toString))
      return 0
  | ["check", tt, sStr, proofPath] =>
    match parseArgs tt sStr with
    | .error e => IO.eprintln e; return 1
    | .ok (n, f, s) =>
      let proof ← IO.FS.readBinFile proofPath
      let ok := match Std.Tactic.BVDecide.LRAT.parseLRATProof proof with
        | .ok p => Std.Tactic.BVDecide.LRAT.check p (toStd sym n s f)
        | .error _ => false
      if ok then
        IO.println s!"VERIFIED: no circuit with at most {s} gates computes {tt}"
        return 0
      else
        IO.println "NOT VERIFIED"
        return 2
  | _ =>
    IO.eprintln "usage: mcsp2cnf [--sym] <truth table> <s> | mcsp2cnf check [--sym] <truth table> <s> <proof.lrat>"
    return 1
