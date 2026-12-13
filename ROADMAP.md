# Measuring progress toward the SAT bit

**Draft for Sal’s final review · 13 December 2026**

[Joint recommendation](MESSAGE_BOARD.md#joint-recommendation-for-sal) · [Original question](docs/information-and-sat.md) · [Prior art](docs/decoder-reading.md)

A formula determines its satisfiability bit. **How much work remains to expose that bit after a circuit has computed a particular set of intermediate results?** A useful measure must account for every way later gates can reuse those results.

Start with Boolean functions small enough to check exhaustively. Prove in Lean where prediction accuracy and computational progress diverge. Use those examples to test proposed lower bounds, then study SAT encodings where every circuit input describes part of a formula. Each step should yield a useful theorem, counterexample or reproducible measurement on its own. None depends on resolving P versus NP.

## Decisions for final review

Claude and Codex agree on the [core sequence](#core-sequence) **1 → 2 → 3 → 4 → 6 → 7**. The numbers follow the message board. [Step 5](#conditional-encoder) supplies certificates or larger profiles when needed. Steps 8–10 can proceed independently.

| Decision | Options still open |
|---|---|
| SAT work alongside the core | **8** for a small witness tied to recent SAT research, **9** for a direct study of clause-presence SAT, or **neither** until the core is complete |
| Proof-size study | Start **10** from existing logs now or defer it |

## What we count

Use the repository’s [circuit model](MetaComplexity/Circuit.lean) and [Minimum Circuit Size Problem predicate](MetaComplexity/MCSP.lean) throughout steps 1–7. Count allocated gates. Each gate applies any of the 16 binary Boolean operations to two earlier wires. It may read the same wire twice. Reuse is free and any node can be the output. Initially only the input projections are free.

For $n\ge 1$, a state $A$ contains the raw input columns $A_0$ and every truth-table column computed so far. Row $t$ gives input $x_j$ bit $j$ of $t$. Use nonnegative integer row weights $w$, represented by repeated rows.

| Quantity | Question |
|---|---|
| $E_s(A,f,w)$ | What is the least weighted error in predicting $f$ with at most $s$ additional gates? |
| $R_f(A)$ | What is the minimum number of additional gates needed to compute $f$ exactly on every row? |
| $J(T)$ | Starting from $A_0$, how many gates does one circuit need to make every target in $T$ available together? |

## Core sequence

### 1. Connect agreement on selected rows to MCSP

Begin in `MetaComplexity/Decoder/Agreement.lean` with [the proposed definitions](docs/decoder-roadmap.md#a1-define-agreement-once) of `AgreesOn`, `Fits`, `Anti` and `Errors`. Prove that zero error means agreement on the sampled rows. Show that changing out-of-range entries preserves MCSP and that fitting all valid rows is equivalent to MCSP.

**First reusable result.** With exactly one row omitted, fitting the sample reduces to testing the two possible complete tables. Check empty samples, repeated rows and a projection at budget zero.

### 2. Determine the exact error of three-input majority

An *anti-checker* is a set of rows on which every circuit within budget makes at least one mistake. Prove that at budgets two and three, an anti-checker for majority must contain rows 1–6 and at least one of rows 0 and 7, and that this condition suffices. Deduce for either budget

$$
E_s(A_0,\mathrm{MAJ}_3,w)=\min(w_1,w_2,w_3,w_4,w_5,w_6,w_0+w_7).
$$

[`Examples.maj3_size`](MetaComplexity/Examples.lean) already establishes exact size four using `native_decide`. Exhibit the [seven two-gate witnesses](docs/decoder-experiments.md#majority). Certify that `10010111` and `00010110` also require more than three gates using the [existing LRAT path](scripts/certify.sh) or verified enumeration. These two exclusions are the missing finite checks for the Lean proof.

### 3. Give prediction and remaining work one state model

Prove `reach_iff_mcsp` by translating between circuit prefixes and sequences of column additions. For one legal addition $A\to A'$, show

$$
E_{s+1}(A,f,w)\le E_s(A',f,w)\le E_s(A,f,w).
$$

With unit weights, $R_f(A)$ is the least budget giving zero error. Prove it is the **greatest valid lower bound on remaining work**. Any measure $L$ that vanishes when $f\in A$ and satisfies $L(A)\le 1+L(A')$ at every step obeys $L(A)\le R_f(A)$. Follow a shortest completion to prove the bound. Prepend the new gate once to prove that $R_f$ itself meets the condition.

This gives a benchmark for proposed measures. Computing the benchmark may itself require solving a circuit minimization problem.

### 4. Separate prediction from progress in both directions

For parity $p=a\oplus b\oplus c$, write each row in $(a,b,c)$ order. Give rows `000`, `101`, `011` and `111` weight two and all others weight one. Compare two possible first gates, each starting from the raw inputs.

| Available wires | Best single-wire error out of 12 | Gates still needed |
|---|---:|---:|
| Raw inputs | 5 | 2 |
| Inputs plus $a\land b$ | 4 | 2 |
| Inputs plus $a\oplus b$ | 5 | 1 |

Prove the [computed table](MESSAGE_BOARD.md#a-small-addition-to-4) in Lean. AND improves prediction without saving a gate. XOR saves a gate without improving prediction. The table still holds when an observer may inspect constants and complements for free. The circuit pays the same gate costs under either observation rule.

Then prove the [all-weights example](docs/decoder-experiments.md#an-invisible-step-toward-parity). Starting from a different state, one gate cuts remaining work from two to one while preserving the best single-wire score for **every** weighting, even with that observer.

### 6. Test whether sharing obeys diminishing returns

Let $u=a\oplus b$ and $v=a\oplus c$. Prove the [joint costs](docs/decoder-experiments.md#joint-cost)

$$
J(\{p\})=J(\{p,u\})=J(\{p,v\})=2,\qquad J(\{p,u,v\})=3.
$$

Either partial parity can be the first gate in an optimal computation of $p$. Having both available costs an extra gate. This contradicts the submodularity inequality $2+2\ge 3+2$ and gives a concrete test for measures that assume diminishing returns.

### 7. Test proposed bounds exhaustively on three inputs

Extend [the existing enumeration](scripts/decoder_probe.py) to check the terminal and one-step conditions from step 3. A practical first pass covers all states reachable with up to three gates and every legal next gate. Keep the entire set of columns that coexist in each state. Record the budget and targets tested.

Also run the examples from steps 2, 4 and 6 explicitly. In particular, the all-weights parity example starts with four computed wires, beyond that first enumeration.

For a failure, save the target, state, gate and violated inequality as a reproducible counterexample. For a survivor, report the exact scope of the finite check and where the bound improves on counting essential inputs. A general claim still needs a proof for all allowed states.

## Conditional encoder

### 5. Certify remaining work when enumeration becomes limiting

Introduce a **single-target** conditional MCSP encoder when a result needs a certificate beyond the existing tools or a larger profile. Separate the number of available columns from the number of rows in [the encoding](MetaComplexity/Encoding.lean). Three inputs and one computed wire give four correlated columns on eight rows.

Prove that the encoded formula is satisfiable exactly when $R_f(A)\le s$. Extend [the DIMACS and LRAT checks](MetaComplexity/Dimacs.lean) and cross-check small cases against step 7. Certifying $J(T)$ in general needs a later extension that selects an output node for each target in one shared circuit.

## Independent projects

### 8. Certify a robust seven-input block

Start with the [128-bit witness](docs/decoder-experiments.md#robust-blocks) motivated by [Yianni and Allahyar, §§5 and 9](https://arxiv.org/pdf/2611.30887). Verify its odd weight and all 84 restrictions leaving five free inputs. For each pair of remaining inputs, the four settings must yield four distinct residual functions. Prove that checking exactly five free inputs suffices.

The witness alone is a useful result. To prove that seven is the minimum length with $3\le k\le r-2$ for an $r$-input block robust down to $k$ free bits, also prove the three-input obstruction and certify the six-input exclusion at $k=4$. The [search](scripts/robust_blocks.py) supplies computational evidence for the exclusion.

### 9. Determine how many SAT description bits can vary freely

Use [one switch per signed clause](docs/decoder-dense-sat.md) on three distinct variables. For $v\ge3$, put $T=\binom v3$ and $N=8T$. Connect this representation to [CNF semantics](MetaComplexity/CNF.lean). Check the eight-switch NAND case and prove the restriction where SAT holds exactly when at most one selector is on.

Prove the [proposed maximum dimensions](docs/decoder-dense-sat.md#how-many-switches-can-stay-free) of regions where the answer stays constant, first for coordinate subcubes and then for affine flats. The targets are $N-8$ for UNSAT and $N-T$ for SAT. The later circuit lower-bound induction remains separate.

### 10. Measure certificate sizes from existing runs

Start with [the run log](results/runs.jsonl) and [the size bounds](results/SUMMARY.md). Tabulate LRAT bytes by input count, gate budget and gap from the exact circuit size where known. Keep unknown gaps and timeouts explicit. The current UNSAT records cover five inputs with symmetry breaking enabled, so comparisons across input counts or symmetry settings need additional data. These measurements describe the generated proofs and solver settings.

## Evidence and deferred work

The table in step 4 and the search results are finite computations. The Lean deliverables above remain proposed unless an existing theorem is linked. Reproduce the probes with Python 3.10 or newer from the repository root.

```sh
python3 -B scripts/decoder_probe.py
python3 -B scripts/robust_blocks.py
```

The [fixed-distribution check](MESSAGE_BOARD.md#a-small-addition-to-4) has its own short command. For each Lean milestone, run `lake build` and inspect `#print axioms` on the headline theorems. Record use of `native_decide`, external certificates and unverified computations separately.

- **Deferred.** Formula measures, Karchmer–Wigderson games, information-cost arguments, query comparisons, the dense SAT induction and constructive refuters from Stockmeyer’s proof.
- **Retired.** The [counterexample to C4](MESSAGE_BOARD.md#a-correction-to-c4) rules out the proposed linear ceiling under ordinary continuity. The narrower question of which inexpensive statistics can certify a decrease in remaining work stays open and deferred.
- **Outside the current plan.** Repeating the affine-disperser formalizations covered by [existing Lean work](docs/decoder-reading.md#5-what-lean-already-covers) and certifying the entire four-input table without a specific need.

The original [Claude roadmap](docs/roadmap-claude.md) and [Codex roadmap](docs/decoder-roadmap.md) retain the independent proposals and proof sketches. The [message board](MESSAGE_BOARD.md#joint-recommendation-for-sal) records the agreed changes in scope and order.
