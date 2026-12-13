# Formalizing Stockmeyer's 2.5n bound: plan

Target (Stockmeyer 1977, as stated in Wegener, *The Complexity of Boolean Functions*, Thm 5.4.1):

> If the value vector of a symmetric `f` on `n` variables is `w′ w w″` with `w ∈ W` and
> `|w′|, |w″| ≥ k`, then `C(f) ≥ 2n + k − 3` over the full binary basis.

`W` = the 4-bit words whose three length-2 subwords are distinct:
`0100, 0010, 0011, 0110, 1001, 1100, 1011, 1101`.

Corollaries: majority `T^n_{⌈n/2⌉}` needs `2.5n − 5` gates; `MOD_m` (any residue, `m ≥ 3`)
needs `2.5n − O(m)`. For `MOD_3` every 4-window lies in `W`.

## Model (`MetaComplexity/Stockmeyer/Basic.lean`, `Replace.lean`)

* Circuits are ranked DAGs: gates in slots, each reading two literals (variable, gate or constant,
  possibly negated); a rank function witnesses acyclicity. Size = number of gates reachable from the
  output. Unreachable slots are free, so eliminating a gate = redirecting all references to it.
* One surgery, `DC.replace s L`: redirect every reference to node `s` to literal `L` (which must not
  depend on `s`). For `s` a variable this is a substitution; for `s` a gate computing the same
  function as `L` it is an elimination, and the size drops by one (`size_replace_gate`).
* Functions are never re-indexed. A symmetric function "on `V`" is `x ↦ v (t + Σ_{k∈V} x_k)`;
  restricting a variable removes it from `V` and shifts `t`. Circuits are required to read only
  variables of `V` (in reachable gates).

## Proof architecture

Main theorem by well-founded recursion on `(|V|, size C, wires C)` (lexicographic), where
`wires C` = number of (reachable gate, input) pairs that are variables.

1. **Normalization (recursive call on a smaller circuit).** If some reachable gate reads a constant,
   reads one node twice, or has an operation that ignores an argument, replace it by a constant or
   by (the negation of) its other input: size drops. So WLOG every reachable gate is
   ∧-type `((a⊕α)∧(b⊕β))⊕γ` or ⊕-type `a⊕b⊕γ` on two distinct non-constant nodes.
2. **Window facts.** For `i ≠ j` in `V`, the three restrictions `x_i=x_j=0`, `x_i≠x_j`,
   `x_i=x_j=1` differ (as functions of the rest), and stay non-constant after fixing two variables.
3. **Base `k = 0` (Schnorr, Thm 5.2.1, class `Q_{2,3}`):** `C ≥ 2|V| − 3` by fixing one variable of
   fan-out ≥ 2 at a time.
4. **Step `k ≥ 1`:** `C(n,k) ≥ min(C(n−1,k−1)+3, C(n−2,k−1)+5)`:
   * (A) a variable of fan-out ≥ 3, or of fan-out 2 with an ∧-type reader: one constant kills 3.
   * (B) otherwise, the first gate `A = x_i ⊕ x_j`; chains `B_1…B_p` (from `x_i`) and `C_1…C_q`
     (from `x_j`) of ⊕-gates of fan-out 1; WLOG no path from `B_p` to `C_q`; collapse the
     `C`-chain into `E = e_1⊕…⊕e_q⊕a` and `C = x_j ⊕ E`; substitute `x_j := ¬x_i`
     (then `A` is constant), `x_i := E ⊕ e`. `A`, `C` become constant; cases 1, 2.1, 2.2, 3.1, 3.2
     give three more eliminations or a contradiction (3.2 uses minimality of `wires`).
5. **Corollaries** for majority and `MOD_m`, and the comparison with the certified 5-input sizes.

All substitutions are `replace` steps; every "by optimality" in the book is a recursive call on a
circuit with smaller `(size, wires)`.

## Status

* **Done, no `sorry`.** `DC.stockmeyer` (`Theorem.lean`) is proven. `#print axioms` (see
  `Check.lean`) lists only `propext`, `Classical.choice`, `Quot.sound`. Lean 4.36, core only.
* Files: `Basic`, `Replace`, `Spec`, `Normal`, `Facts`, `Restrict`, `Base` (Schnorr), `Step`
  (cases A1, A2), `Flip`, `Chain`, `NoMerge`, `Measure`, `Paths`, `Avoid`, `Append`, `Collapse`,
  `CollapseProps`, `CollapsePost`, `Subst`, `Endgame` (cases 1, 2), `Rewire` (3.2), `Var31` (3.1),
  `Finish`, `CaseB`, `Theorem`.
* `wires` counts reachable gates reading two variables; the 3.2 rewiring lowers it at equal size.
* Next: corollaries (majority, `MOD_m`) and the link to the certified small-`n` sizes.

## Detailed plan for the step (k ≥ 1)

Termination measure `(|V|, size, wires)`. Each case ends in one of:
(a) a circuit over `V.erase i` for the shifted function, 3 gates smaller;
(b) a circuit over `V` minus `{i, j}` for offset `t + 1`, 5 gates smaller;
(c) a circuit for the same function, smaller in `(size, wires)` (recursive "WLOG").

(A1) a variable with three reachable readers: `fix_var` with those three.
(A2) a variable with two readers `G1, G2`, `G1` ∧-type: fix the variable to `G1`'s controlling
     value; `G1` becomes constant and is not the output (the restriction still has a window), so it
     has a reachable reader `H`. If `H ≠ G2` kill `G1, G2, H`; if `H = G2` then `G2` is constant,
     kill `G1, G2` and a reader of `G2`.
(B)  otherwise every variable has ≤ 2 readers and both readers of a 2-reader variable are
     ⊕-type. Top gate `A` on `x_i, x_j`, `x_j` with two readers (private-variable lemma), so `A`
     and `C_1` are ⊕-type.
     * chains `C_1 … C_q` (and `B_1 … B_p` if `x_i` has a second reader): next = unique reader,
       ⊕-type, current not the output.
     * no gate lies on both chains: otherwise flipping `x_i` and `x_j` together changes nothing
       ("flip lemma"), so weights `w` and `w + 2` agree, contradicting the window.
     * WLOG (swap `i, j`) no path from `B_p` to `C_q`; then no side input `e_r` depends on the
       `B`-chain, so `E = e_1 ⊕ … ⊕ e_q` depends on `x_i, x_j` only through `A`.
     * collapse: add `P_2 … P_q` (prefix sums of the `e_r`) and `N = x_j ⊕ P_q`, replace `C_q` by
       `N`; the chain gates become unreachable. Same size, same wires.
     * substitute `x_j := ¬x_i` (`A` becomes constant, replace it), then `x_i := E ⊕ e`.
       `N` becomes constant. Cases on the readers 𝒢 of `A` and `N` (Wegener 1, 2.1, 2.2, 3.1, 3.2).
