import MetaComplexity
import Std.Data.HashMap

/-!
# `mcsp2cnf`: print the circuit-existence CNF in DIMACS format

Usage: `lake exe mcsp2cnf <truth table> <s>`

The truth table is a string of `2 ^ n` characters `0`/`1`; character `t` is `f(t)`, where input
`x_j` of row `t` is bit `j` of `t`. The output is `encode n s f` (proved correct in
`MetaComplexity.encode_satisfiable_iff`) with variables numbered in order of first appearance.
Comment lines `c var <id> <variable>` record the numbering so a model can be decoded.

The numbering and printing below are not verified; they only rename variables.
-/

open MetaComplexity

def parseTable (str : String) : Option (Nat × (Nat → Bool)) := do
  let cs := str.toList
  let n := Nat.log2 cs.length
  if 2 ^ n != cs.length || cs.any (fun c => c != '0' && c != '1') then none
  else some (n, fun t => cs.getD t '0' == '1')

def number (F : CNF EncVar) : Std.HashMap EncVar Nat × Array EncVar :=
  F.foldl (init := ({}, #[])) fun acc c =>
    c.foldl (init := acc) fun (m, a) l =>
      match l with
      | .var v _ => if m.contains v then (m, a) else (m.insert v (a.size + 1), a.push v)
      | .const _ => (m, a)

def varName : EncVar → String
  | .val i t => s!"val {i} {t}"
  | .op i a b => s!"op {i} {a.toNat} {b.toNat}"
  | .sel i j k => s!"sel {i} {j} {k}"

def main (args : List String) : IO UInt32 := do
  match args with
  | [tt, sStr] =>
    match parseTable tt, sStr.toNat? with
    | some (n, f), some s =>
      if s == 0 then
        IO.eprintln "s must be at least 1"; return 1
      let F := encode n s f
      let (m, vars) := number F
      let out ← IO.getStdout
      out.putStrLn s!"c mcsp2cnf n={n} s={s} table={tt}"
      for h : i in [0:vars.size] do
        out.putStrLn s!"c var {i + 1} {varName vars[i]}"
      out.putStrLn s!"p cnf {vars.size} {F.length}"
      for c in F do
        let lits := c.filterMap fun l => match l with
          | .var v b => (m.get? v).map fun k => if b then s!"{k}" else s!"-{k}"
          | .const _ => none
        out.putStrLn (" ".intercalate (lits ++ ["0"]))
      return 0
    | _, _ =>
      IO.eprintln "bad arguments: expected a 0/1 truth table of length 2^n and a number s"
      return 1
  | _ =>
    IO.eprintln "usage: mcsp2cnf <truth table> <s>"
    return 1
