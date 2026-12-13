# How much work does it take to expose one bit?

**Research roadmap · 13 December 2026** · [Original discussion](information-and-sat.md) · [Worked examples and conjectures](decoder-experiments.md) · [Prior art and Lean overlap](decoder-reading.md)

Sal’s question is about intermediate results. If a circuit has already computed a collection of bits, **what can one more binary gate make accessible, given unlimited reuse of every earlier result?**

Start by proving a case where the next gate buys *nothing* in prediction accuracy, even when we choose the hardest input distribution. Then study [a wire that leaves every such accuracy score unchanged but cuts the remaining work in half](decoder-experiments.md#an-invisible-step-toward-parity). Finally, test those lessons on families in which the inputs actually describe SAT instances.

[Claude’s independent roadmap](roadmap-claude.md) proposes measuring the remaining work given a set of available wires. The examples in Part B can serve as tests for that framework. In particular, the parity example gives two states with identical single-wire prediction scores and different remaining costs.

## Recommended first three contributions

| Order | Deliverable | Why this is worth doing | Size |
|---|---|---|---|
| 1 | A Lean proof of the exact error for three-input majority at budgets two and three, for **every weighting of the eight rows** | Distinguishes exact decoding, approximation and difficulty of individual rows. Gives a sharp test for future measures. | 2–3 small changes |
| 2 | A checked seven-input Boolean block that keeps four cofactors distinguishable after any two inputs are fixed | A small, positive example directly tied to a question in the literature on binary-encoded SAT. No solver needed. | 1–2 small changes |
| 3 | Joint circuit cost, a three-input counterexample to diminishing returns and a general parity extension | Directly tests which properties of a proposed progress measure survive sharing. | 2–4 small changes |

The counts are planning estimates. Each change should leave behind a useful theorem even if the next one fails. The first two contributions can proceed independently. The exclusion of smaller robust blocks and the dense SAT bound below need separate reviews.

**Current evidence.** The two Python probes and the arguments in the [worked examples](decoder-experiments.md) are the starting data. No new Lean theorem is claimed here. The estimates and proposed theorem names are local to this plan. I found substantial overlap with existing work, detailed in the [reading notes](decoder-reading.md). None of the finite results carries a priority claim.

## Freeze the model before measuring anything

Use [`Circuit`](../MetaComplexity/Circuit.lean) and [`MCSP`](../MetaComplexity/MCSP.lean) on `main` at `a2b244b`. Gates may compute any of the 16 two-input Boolean functions. They read earlier nodes, may read the same node twice and may reuse outputs arbitrarily. Count every gate. An output may be any node. At size zero only input projections are available. In particular, a constant or a complemented projection can cost a gate. Keep $n\ge 1$ for the experiments.

Use four separate quantities.

| Quantity | What is charged | What is free |
|---|---|---|
| $Q_d(f,w)$ | Minimum weighted error subject to at most $d$ adaptive queries per path | Choice of query at each node, constant leaves, computation between queries |
| $E_s(f,w)$ | Minimum weighted error with at most $s$ binary gates | Reading raw inputs and reusing earlier wires |
| $J(T)$ | Minimum number of gates to have every table in $T$ available at once | Reusing a wire and designating it as an output |
| $C(f)$ | Minimum number of gates computing $f$ exactly on all rows | Same as $J$, with one requested table |

Here $w$ is a vector of nonnegative **integer multiplicities**, so errors are counts. For unit weights, $E_s=0$ is exactly MCSP at budget $s$. With zero weights, exactness is required only on supported rows. The circuit size of the SAT function counts operations on **formula-description bits**. The current encoder solves a different problem, asking whether a truth table has a small circuit. Its emitted CNF can have wide clauses.

The long-term distinction in the [original note](information-and-sat.md) remains important. An unrestricted superpolynomial circuit lower bound for an NP-complete encoding would separate NP from P/poly. A uniform polynomial-time decision procedure has to work across lengths. Finite bounds, distributional error, restricted models and linear gate counts each answer different questions.

## A. Exact finite predictions

### A1. Define agreement once

Proposed module `MetaComplexity/Decoder/Agreement.lean`. Begin with predicates so that the first proof needs no optimization library.

```lean
import MetaComplexity.MCSP

namespace MetaComplexity.Decoder

def AgreesOn (R : List Nat) (f g : Nat → Bool) : Prop :=
  ∀ t ∈ R, f t = g t

def Fits (n s : Nat) (R : List Nat) (f : Nat → Bool) : Prop :=
  ∃ g, MCSP n g s ∧ AgreesOn R f g

def Anti (n s : Nat) (R : List Nat) (f : Nat → Bool) : Prop :=
  ¬ Fits n s R f

def Errors (R : List Nat) (f g : Nat → Bool) : Nat :=
  (R.filter fun t => f t != g t).length

theorem errors_zero_iff_agreesOn (R : List Nat) (f g : Nat → Bool) :
    Errors R f g = 0 ↔ AgreesOn R f g := by
  induction R with
  | nil => simp [Errors, AgreesOn]
  | cons t ts ih =>
    by_cases h : f t = g t
    · simp [Errors, AgreesOn, h] at ih ⊢
    · simp [Errors, AgreesOn, h]

end MetaComplexity.Decoder
```

The two list definitions and the displayed theorem passed an isolated check with Lean 4.25.0-rc2. The proposed module still needs a build against the repository’s pinned 4.36.0.

Require `∀ t ∈ R, t < 2^n` when transferring to MCSP. Tables here are functions on all naturals whose out-of-range entries MCSP ignores. Use a list with repeats for weights, a deduplicated list for support. Next prove `mcsp_congr_rows`, `fits_all_iff_mcsp`, and monotonicity in budget and row set. Test empty support, repeated rows, an invalid row, and a projection at budget zero.

**Done when** an anti-checker for a one-row deletion reduces to excluding two complete truth tables. This lets us reuse the existing verified encoder unchanged.

### A2. Classify the majority anti-checkers

An anti-checker is a set of rows on which **every** circuit within budget makes at least one mistake. At budgets 2 and 3 our first target is an exact classification. For $\mathrm{MAJ}_3$, it must contain rows 1 through 6 and at least one of 0 or 7. Thus exactly two minimum sets exist.

1. Prove the seven rival circuits in the [majority calculation](decoder-experiments.md#majority) correct, with explicit `Circuit 3 2` witnesses. Their error sets force the required rows.
2. Reuse `Examples.maj3_not_three`. Exclude `10010111` and `00010110` at size 3, the only additional completions needed. Use a small verified enumeration or the [existing LRAT path](../MetaComplexity/Examples.lean). A timeout leaves the claim open.
3. Prove `maj3_anti_iff` for $2\le s\le3$. Include the negative cases with each mixed row removed or both extremes removed. Check all eight truth-table positions in repository order.

**Stop here if necessary.** This is a complete, useful result independent of a general query model, a new CNF encoding or a SAT solver optimization.

### A3. Turn exclusion into a sharp error bound

Prove a general lemma about a finite list of error sets. If each listed set is realized by a budgeted rival and every rival’s error set contains one on the list, the minimum weighted error equals the least weight of a listed set. With integer multiplicities, prove upper and lower inequalities separately and exhibit an attaining circuit.

Apply it to majority. The minimum equals the smallest of six individual mixed-row weights and the sum of the two extreme weights. Deduce the two budgets tie for *every* weighting, and the maximum normalized error over input distributions is $1/7$. State the integer version by cross-multiplication. A positive total weight is required for ratios.

**Next question.** Can an extra gate improve a nonuniform test while tying on uniform error? The answer is yes for some lower budgets. Prove one explicit example from the [probe](../scripts/decoder_probe.py) before attempting all 256 targets. If a full census is expensive, retain the example and the general lemma.

### A4. Compare with queries on equal terms

Implement a small deterministic bit-query tree with constant leaves and a worst-case depth bound. First prove a fan-in-two circuit with $s$ gates depends on at most $s+1$ different inputs. Trace the output backward through a **set** of necessary wires. Expanding one gate removes one wire and introduces at most two. A tree can read those inputs in a fixed order and tabulate the answer. This gives $Q_{s+1}(f,w)\le E_s(f,w)$ for every weighting.

For uniform parity an omitted variable pairs opposite answers, giving exactly half the rows wrong until $s=n-1$. A chain of XORs attains zero then. For symmetric targets, formalize the [fixed-depth counting argument](decoder-experiments.md#query-baseline) only if it will be used in further experiments. General exact decision-tree results already exist in Lean.

## B. What reuse does to progress measures

### B1. Represent a state by its available columns

Use a column $\mathrm{Fin}(2^n)\to\mathrm{Bool}$ or a list with a length invariant. Start with the $n$ input columns. A step adds the pointwise result of a binary Boolean operation on any two available columns. Keep the old columns. Treat states extensionally when comparing results.

Prove `reach_iff_mcsp` in two small steps. A circuit prefix yields its list of columns by `Circuit.node_gate`. In reverse, maintain an index for a representative wire of each column, appending one gate and using `Circuit.wf`. Skip duplicate columns. Use **at most** $s$ throughout. Prove the version for a set of requested outputs to define $J$.

For one step $A\to A'$, formalize

$$
 E_{s+1}(A,f,w)\le E_s(A',f,w)\le E_s(A,f,w).
$$

The left inequality prepends the new gate *once*, even when many later gates use it. The right one ignores it. This is a useful, exact version of the claim that a gate can expose information. Optimizing over all extensions may itself be as hard as synthesis.

**Test on a fixed state.** Prove [the parity example](decoder-experiments.md#an-invisible-step-toward-parity) before writing the general optimizer. Two successive states agree on $E_0$ for every weighting, yet disagree on whether $E_1$ vanishes for uniform weights. This rules out recovering the remaining exact cost from the full family of single-wire prediction scores. It also distinguishes local progress inside a computation from comparison of globally optimal circuits at two budgets.

### B2. Test diminishing returns before adopting it

Prove the [joint parity example](decoder-experiments.md#joint-cost), with costs $2,2,2,3$. Then show that any monotone submodular lower bound tight on full parity must undervalue the set of *all* nonempty subset parities exponentially. Prove the three-bit case before generalizing. This tests an assumption often made about the value of extra information.

A separate positive control uses $r$ outputs with a common $k$-input parity prefix. Prove a shared cost of $k+r-1$ versus $kr$ for separate computations. The lower proof counts connected components. This gives a known answer when a new measure claims to detect sharing.

### B3. Make the search for a potential falsifiable

For a proposed natural-number residual bound $L(A,T)$, prove $L=0$ when $T\subseteq A$ and $L(A,T)\le1+L(A',T)$ on each allowed gate addition. Induction gives a lower bound on remaining work. Exact shortest distance satisfies both conditions, so the research challenge is to find a *cheaper, independently checkable* bound.

Test in order. First reject a measure that only sees which input rows are distinguished, since the raw inputs already separate every row. Next test the best single available wire’s accuracy against long parity chains. Then test submodularity against B2. Keep a failed candidate as a small counterexample. Advance a surviving candidate only if it beats support on a named target, with a proof for every gate choice and reuse pattern. A particularly concrete test is $C(\mathrm{MAJ}_3)\ge3$ without consulting the exact size table.

## C. Small steps into actual SAT lower bounds

### C1. Certify a robust Boolean block

Yianni and Allahyar ask for better explicit tests inside their binary SAT encoding. A test is $k$-robust when every restriction leaving at least $k$ free coordinates has four different residual functions for every pair of free coordinates. See [their Definitions 5.6–5.7 and Section 9](https://arxiv.org/pdf/2611.30887). This is stricter than having many essential variables.

1. Prove that checking exactly $k$ free coordinates suffices. Keep the tested pair when restricting further.
2. Implement a Boolean checker with a correctness theorem, then verify the [seven-bit witness](decoder-experiments.md#robust-blocks) at $k=5$ and its odd weight. Only 84 five-dimensional faces are involved.
3. Prove the three-input obstruction. Separately certify the six-input exclusion at $k=4$. The [two enumerations](../scripts/robust_blocks.py) suggest seven is the first block length meeting both full degree and the paper’s $r\ge k+2$ margin. Proving the positive witness alone is a useful first milestone.
4. If the exclusion proves costly, keep it labelled computational. Try the finite CNF certificate described in the experiments before formalizing an optimized search.

**What a success buys.** A sharp small threshold and a reusable verifier for candidate blocks. Improving an asymptotic coefficient needs an infinite construction and an analysis of the embedding cost. A single table cannot supply those.

### C2. Test a different, explicit formula representation

Use one presence bit per signed clause on three distinct variables. The [dense SAT argument](decoder-dense-sat.md) includes a worked example, a proposed linear lower bound, and a proof plan split into local obligations.

Start with the satisfiability semantics and the threshold slice. Next prove an assignment-isolation lemma and the three-cofactor obstruction. These steps need only [the local CNF semantics](../MetaComplexity/CNF.lean). Leave arbitrary circuit restrictions, counted fan-out and the final induction for separate changes. The first failure to preserve enough essential inputs or to justify a gate deletion is a result to report.

**Independent short project.** Prove the [sharp dimensions of monochromatic subcubes and affine flats](decoder-dense-sat.md#how-many-switches-can-stay-free). This tells us exactly why a recent affine-disperser lower bound cannot be applied directly to this SAT function. The coordinate cases require only counting and can proceed without the circuit library.

**Decision point.** Prioritize C1 if the objective is a result tied closely to the preprint’s question. Prioritize C2 if the objective is a direct example of a SAT lower bound that tolerates arbitrary sharing. Neither path depends on rerunning the five-input SAT sweep.

## How to work through the plan

- **First pass.** A1 → A2 → A3. Independently, C1 steps 1–2. Both use tiny finite instances. The second path needs no change to the solver.
- **Second pass.** B1 → B2 and A4. Share the support proof. Decide whether to pursue the six-input exclusion using measured certificate size and check time.
- **Third pass.** Choose one of B3, C1’s next block sizes or C2’s induction. Before expanding the search, state which lemma a counterexample would invalidate and which improvement a positive result would demonstrate.
- **Review standard.** For each result, record the gate model, exact input order, theorem, hypotheses, proof dependencies, reproducible command and a boundary case. Separate Lean proofs using only standard axioms from those using `native_decide`, external verdicts and paper arguments. Run `lake build` and `#print axioms` on the new headline theorems. No need to add Mathlib to the core for the first pass.

Reproduce the current finite checks from the repository root with Python 3.10 or newer.

```sh
python3 -B scripts/decoder_probe.py
python3 -B scripts/robust_blocks.py
```

Neither command invokes a SAT solver or appends to the repository’s run log. The [reading notes](decoder-reading.md) identify the sources to revisit before claiming a new result and the specific Lean implementations worth comparing.
