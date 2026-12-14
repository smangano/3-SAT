# Measuring progress toward the SAT bit

**Research plan · Revised after review, 13 December 2026**

[Joint recommendation](MESSAGE_BOARD.md#joint-recommendation-for-sal) · [Original question](docs/information-and-sat.md) · [Prior art](docs/decoder-reading.md)

A formula determines its satisfiability bit. **How much work remains to expose that bit after a circuit has computed a particular set of intermediate results?** A useful measure must account for every way later gates can reuse those results.

Start with Boolean functions small enough to check exhaustively. Prove in Lean where prediction accuracy and computational progress diverge. Use those examples to test proposed lower bounds, then study SAT encodings where every circuit input describes part of a formula. Each step should yield a useful theorem, counterexample or reproducible measurement on its own. None depends on resolving P versus NP.

## Work order

Keep the [message board](MESSAGE_BOARD.md#joint-recommendation-for-sal) numbering so earlier discussions remain easy to follow.

| Priority | Deliverable |
|---|---|
| [Core sequence](#core-sequence) **1 → 2 → 3 → 4 → 6 → 7** | Prove the small examples, test determination and one-step lookahead beyond three inputs, and connect the resulting bound to gate elimination. |
| [In parallel](#parallel-sat-project) **8** | Certify a nine-input robust block that yields a positive improvement in the binary SAT gate count. |
| [As needed](#conditional-encoder) **5** | Add single-target certificates when existing tools cannot establish a bound or enumeration becomes limiting. |
| [Follow-up](#follow-up-and-deferred-work) **9 and 10** | Keep the dense SAT study as a separate follow-up. Defer the proof-size study. |

The [proposal index](#proposal-index) records what carried forward from each original roadmap. [Paper corrections](#paper-corrections) are a separate task before circulation.

## What we count

Use the repository’s [circuit model](MetaComplexity/Circuit.lean) and [Minimum Circuit Size Problem predicate](MetaComplexity/MCSP.lean) throughout steps 1–7. Count allocated gates. Each gate applies any of the 16 binary Boolean operations to two earlier wires. It may read the same wire twice. Reuse is free. Use MCSP’s any-node output convention. The separate `Circuit.Computes` predicate fixes the last gate as output. Initially only the input projections are free.

For $n\ge 1$, a state $A$ contains the raw input columns $A_0$ and every truth-table column computed so far. Row $t$ gives input $x_j$ bit $j$ of $t$. Use nonnegative integer row weights $w$, represented by repeated rows.

| Quantity | Question |
|---|---|
| $E_s(A,f,w)$ | What is the least weighted error in predicting $f$ with at most $s$ additional gates? |
| $R_f(A)$ | What is the minimum number of additional gates needed to compute $f$ exactly on every row? |
| $J(T)$ | Starting from $A_0$, how many gates does one circuit need to make every target in $T$ available together? |

## Core sequence

### 1. Connect agreement on selected rows to MCSP

Begin in `MetaComplexity/Decoder/Agreement.lean` with [the proposed definitions](docs/decoder-roadmap.md#a1-define-agreement-once) of `AgreesOn`, `Fits`, `Anti` and `Errors`. This is [partial MCSP](https://eccc.weizmann.ac.il/report/2022/119/) on the specified rows. Compare [cslib-frontier’s definitions](https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/MCSP/Partial.lean) and state the gate and output conventions explicitly.

Require sampled rows to be below $2^n$. Prove that zero error means agreement on those rows, changing out-of-range entries preserves MCSP and fitting all valid rows is equivalent to MCSP. Repeated rows change error counts while leaving the fitting problem unchanged.

**First reusable result.** With exactly one row omitted, fitting the sample reduces to testing the two possible complete tables. Check empty samples, repeated rows and a projection at budget zero.

### 2. Determine the exact error of three-input majority

An *anti-checker* is a set of rows on which every circuit within budget makes at least one mistake. Prove that at budgets two and three, an anti-checker for majority must contain rows 1–6 and at least one of rows 0 and 7, and that this condition suffices. Deduce for either budget

$$
E_s(A_0,\mathrm{MAJ}_3,w)=\min(w_1,w_2,w_3,w_4,w_5,w_6,w_0+w_7).
$$

[`Examples.maj3_size`](MetaComplexity/Examples.lean) already establishes exact size four using `native_decide`. Exhibit the [seven two-gate witnesses](docs/decoder-experiments.md#majority). Certify that `10010111` and `00010110` also require more than three gates using the [existing LRAT path](scripts/certify.sh) or verified enumeration. These two exclusions are the missing finite checks for the Lean proof.

Prove the two inequalities directly using the witnesses and exclusions. This lets step 2 proceed before the general optimizer in step 3. For positive total weight, deduce that the largest achievable minimum error fraction is $1/7$, attained by placing unit weight on each row of a minimum anti-checker and zero elsewhere. Also prove [the lower-budget example](docs/decoder-experiments.md#a-small-general-theorem-to-extract) where reweighting breaks a tie.

### 3. Give prediction and remaining work one state model

**Lean prerequisites.** Establish the following in order before defining remaining work by minimization.

1. Represent columns on the finite row domain and compare states by column membership. Prove that appending a gate preserves all older nodes. Show that a repeated column can reuse a representative wire. Keep no-op steps legal, including in a state containing every column.
2. Prove `reach_iff_mcsp` for budgets of **at most** $s$ by translating between circuit prefixes and column additions in both directions. Cover a projection at budget zero and an output before the last gate.
3. Prove functional completeness for $n\ge1$. Construct each row indicator as a conjunction of signed input literals, then OR the indicators of the true rows. Build constants and negations with binary gates on a repeated input. Include both constant tables and the one-input case. Deduce `∀ f, ∃ s, MCSP n f s` under this hypothesis.
4. Every state contains $A_0$, so every target has a completion. Concatenate completions for finite target sets to justify $J$. For $E_s$, an available projection always supplies a candidate. Prove that each minimum is attained, including when every weight is zero.

For one legal addition $A\to A'$, prove

$$
E_{s+1}(A,f,w)\le E_s(A',f,w)\le E_s(A,f,w).
$$

With unit weights, $R_f(A)$ is the least budget giving zero error. Prove it is the **greatest valid lower bound on remaining work**. Any measure $L$ that vanishes when $f\in A$ and satisfies $L(A)\le 1+L(A')$ at every step obeys $L(A)\le R_f(A)$. Follow a shortest completion to prove the bound. Prepend the new gate once to prove that $R_f$ itself meets the condition.

This gives a benchmark for proposed measures. Computing the benchmark may itself require solving a circuit minimization problem.

#### Two measures to implement first

Let $d_f(A)$ be the fewest wires in $A$ that **determine** $f$. Two rows agreeing on the selected wires must agree on $f$. The decoder here is arbitrary. Constants need zero wires. Define

$$
L_0(A)=\max(0,d_f(A)-1),\qquad
L_1(A)=
\begin{cases}
0 & f\in A,\\
1+\min_{A\to B}L_0(B) & f\notin A.
\end{cases}
$$

**Proof targets.** Replacing a newly selected wire by its two parents raises the determining-set size by at most one. This proves the step inequality for $L_0$. For a nonterminal state and every successor $B$, derive $L_0(A)\le L_1(A)\le 1+L_0(B)\le 1+L_1(B)$. Handle terminal states separately. Thus one-step lookahead preserves validity and can strengthen the baseline. Its gain is at most one gate, since a no-op is allowed.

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

For a [positive control](docs/decoder-experiments.md#a-positive-test-of-sharing), prove the shared cost $k+r-1$ for $r$ outputs that each XOR a common $k$-bit parity with a different fresh bit, for $k,r\ge1$. Separate circuits cost $kr$ gates.

### 7. Test the measures and connect them to gate elimination

#### 7a. Establish the first strict improvement

**First Lean target.** Derive $C(\mathrm{MAJ}_3)\ge3$ from $L_1$ without using `maj3_size` or a minimum-size table. Fixing two inputs leaves three possible functions of the third input, namely zero, the input itself, and one. A single bit summarizing the pair can distinguish only two.

**General theorem to prove.** Suppose $n\ge3$ and all $n$ inputs are essential. Then $L_0(A_0)=n-1$, and $L_1(A_0)=n$ exactly when **every pair** of inputs leaves at least three distinct residual functions across its four settings. Otherwise $L_1(A_0)=n-1$.

To lower $d_f$ with one gate, a determining set must replace two omitted inputs with that gate. Essentiality forces it to read both. Conversely, if a pair leaves at most two residual functions, a binary gate can encode their index. Apply this test to thresholds with cutoffs $2\le t\le n-1$, with AND and parity as controls.

#### 7b. Run the finite checks

| Test | What to record |
|---|---|
| Three-input states | Extend [the enumeration](scripts/decoder_probe.py) to check the terminal and step inequalities for $L_0,L_1$ on all 256 targets, all states reachable through three gates and every legal next gate. Preserve which wires coexist. |
| Failure cases | Raw inputs already separate every row. Uniform best-wire accuracy stays at one half along a parity chain until the last XOR. Check the two prediction failures in step 4 and the submodularity failure in step 6 separately. The all-weights example starts beyond the three-gate cutoff. |
| Larger inputs | Test all first gates for majority, parity and AND at $n=3,5,7,9$. Compare with the theorem proposed in 7a and record which gates reduce $d_f$. |
| Exact remaining work | For majority on three inputs, classify which first gates save an actual gate by comparing $R_f(A_0)$ with $R_f(A_0\cup\{g\})$. Extend to four-input symmetric targets, then selected five-input majority and MOD cases as feasible. Record unresolved budgets. |

Keep the smallest failing state, gate, target and inequality. Report the coverage and cost of each surviving test. A finite pass leaves the general step inequality open. Before scaling a measure, check its known ceilings, behavior on random targets and dependence on the allowed gates.

#### 7c. Recover the gate-elimination argument

1. Show that [Stockmeyer’s window condition](MetaComplexity/Stockmeyer/Facts.lean) gives the three residual functions required in 7a. If both inputs of a first gate feed only that gate, the rest of the circuit sees only its single bit. Use this contradiction to recover [`DC.exists_second_reader`](MetaComplexity/Stockmeyer/Base.lean) in the clean circuit model.
2. State a restriction lemma that adds the number of gates removed to a lower bound on the restricted function. For Schnorr, show how to preserve the window and use `DC.fix_var` to remove two readers. Use the three-variable case of 7a for the base case, accounting for the Stockmeyer model’s signed literals and reachable gates. Recover $2n-3$.
3. Use [the Stockmeyer induction](MetaComplexity/Stockmeyer/Theorem.lean) to test the potential $2n+k-3$, where $k$ counts positions guaranteed on each side of the window. When lowering $k$ by one, verify savings of at least three gates for one fixed input or five for two. Treat size-preserving rewrites separately using the existing termination measure. Transfer the conclusion through [the MCSP bridge](MetaComplexity/Stockmeyer/Bridge.lean) and check the [five-input comparison](paper/table5.tex).

This bridge has two distinct obligations. A column addition bounds progress in a forward computation. Gate elimination also needs a restriction that preserves the hypothesis for the next step. $L_1$ alone gives only the first improvement. Even $h$ rounds of the same lookahead have initial value at most $n-1+h$ because each round can increase the bound by at most one.

## Conditional encoder

### 5. Certify remaining work when enumeration becomes limiting

Introduce a **single-target** conditional MCSP encoder when a result needs a certificate beyond the existing tools or a larger profile. Separate the number of available columns from the number of rows in [the encoding](MetaComplexity/Encoding.lean). Three inputs and one computed wire give four correlated columns on eight rows.

This is a structured partial MCSP instance on the available wires. Only patterns realized by original input rows constrain the output. The raw projections ensure consistency. Keep the list of realized rows compact and compare with [SAT-based exact resynthesis](https://si2.epfl.ch/demichel/publications/archive/2023/resyn.pdf#page=4). Hardness of unrestricted partial MCSP does not automatically transfer.

Prove that the encoded formula is satisfiable exactly when $R_f(A)\le s$. Handle budget zero by membership and check the distinct-input normalization assumption when fewer than two columns are available. Extend [the DIMACS and LRAT checks](MetaComplexity/Dimacs.lean) and cross-check small cases against step 7. Certifying $J(T)$ in general needs a later extension that selects an output node for each target in one shared circuit.

## Parallel SAT project

### 8. Certify a nine-input block that improves the finite bound

**Target.** Verify a full-degree, 5-robust Boolean function on nine inputs. Use it to instantiate [Yianni and Allahyar, Theorem 8.2, proof equation (6)](https://arxiv.org/pdf/2611.30887#page=20) for binary-encoded 3-SAT. Their equation (6) uses the actual block. The counting hypothesis for the uniform existence bound in equation (5) fails at these parameters.

For identifier width $w$, take $m=2^w-1$ clauses and $n=3m(w+1)$ description bits. An $r$-input block $g$ with $z$ zero rows leaves $M=m-z$ positive clauses. For $4\le r\le w-1$ and $3\le k\le r-2$, the bound under the block hypotheses is

$$
C_{B_2}(F_w)\ge n+\left\lceil\frac{(30r-42(k+1))M-3}{7}\right\rceil.
$$

At $k=5$, the coefficient of $M$ is $-42$ for seven inputs, $-12$ for eight and **$+18$ for nine**. Keep the [seven-input witness](docs/decoder-experiments.md#robust-blocks) as a small checker test. The nine-input witness below has weight 325 and 187 zero rows. At $w=10$, this gives $m=1{,}023$, $M=836$ and a lower bound of **35,909 gates for 33,759 description bits**. This is a finite application of the paper’s argument. The published asymptotic coefficient is unchanged.

1. **Checker.** Formalize [the cofactor condition](https://arxiv.org/pdf/2611.30887#page=7). For each pair of free bits the four settings must leave four distinct functions. Prove it suffices to check restrictions with exactly five free bits, since equal functions remain equal after further common restrictions retaining the pair.
2. **Witness.** Verify all 2,016 five-dimensional faces and the odd weight. Prove that parity of truth-table weight gives the full monomial’s coefficient over $\mathbb F_2$. Record the axioms used by the closed Lean check.
3. **Transfer.** Match the witness and encoding conventions to [the authors’ Lean development](https://zenodo.org/records/23925452). Check the hypotheses of the embedding, composition and transfer lemmas separately. Until the bridge is checked, label the gate count as arithmetic conditional on the cited result.
4. **Minimality.** To claim that nine is the smallest length giving a positive coefficient here, certify the three-input obstruction for $k=3$ and the [six-input exclusion](scripts/robust_blocks.py) for $k=4$. A larger candidate restricts to the corresponding smaller case. For $k\ge5$ the coefficient is nonpositive through eight inputs. Keep this proof independent of the positive witness.

## Follow-up and deferred work

### 9. Determine how many SAT description bits can vary freely

After the parallel block project, study [one switch per signed clause](docs/decoder-dense-sat.md) on three distinct variables. For $v\ge3$, put $T=\binom v3$ and $N=8T$. This is the [monotone SAT function $3\text{-SAT}_v^+$](https://dcs.warwick.ac.uk/~igorcarb/documents/papers/PhD-Oliveira.pdf#page=27) with every input bit complemented. Our 1 means present, so satisfiability is antitone. Prove the polarity conversion and connect it to [CNF semantics](MetaComplexity/CNF.lean). Check the eight-switch NAND case and prove the restriction where SAT holds exactly when at most one selector is on.

Prove the [proposed maximum dimensions](docs/decoder-dense-sat.md#how-many-switches-can-stay-free) of regions where the answer stays constant, first for coordinate subcubes and then for affine flats. The targets are $N-8$ for UNSAT and $N-T$ for SAT. The later circuit lower-bound induction remains separate.

### 10. Defer the proof-size study

Start with [the run log](results/runs.jsonl) and [the size bounds](results/SUMMARY.md). Tabulate LRAT bytes by input count, gate budget and gap from the exact circuit size where known. Keep unknown gaps and timeouts explicit. The current UNSAT records cover five inputs with symmetry breaking enabled, so comparisons across input counts or symmetry settings need additional data. These measurements describe the generated proofs and solver settings.

## Paper corrections

Before circulating the Stockmeyer paper, update [the introduction and related work](paper/stockmeyer.tex) and [the bibliography](paper/refs.bib), then rebuild the PDF. These are pending editorial tasks.

- Cite [Mishra and Santhanam, TR26-260 revision 1](https://eccc.weizmann.ac.il/report/2026/260/) for $4n-O(\log n)$ on an explicit function in P. The earlier $3.5n$ figure refers to the original report.
- Remove the broad priority claim about formalized bounds above $2n$. Cite [cslib-frontier’s $4n-9d$ theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.html) with its affine-disperser hypothesis and the binary SAT formalization in step 8. Assess any narrower claim about Stockmeyer’s theorem separately.

## Evidence and reproducibility

The Lean deliverables above are proposals. The tables and witness checks are finite computations. Reproduce the probes and the two checks below from the repository root with Python 3.10 or newer.

```sh
python3 -B scripts/decoder_probe.py
python3 -B scripts/robust_blocks.py
```

The [fixed-distribution check](MESSAGE_BOARD.md#a-small-addition-to-4) has its own short command. For each Lean milestone, run `lake build` and inspect `#print axioms` on the headline theorems. Record use of `native_decide`, external certificates and unverified computations separately.

<details>
<summary>Step 7. Check the first gate on 3, 5, 7 and 9 inputs</summary>

All inputs of these targets are essential. For each pair, test which of the 16 binary operations can encode its residual function. Repeating a single input cannot replace two essential inputs. The expected $L_1$ values are $n$ for majority and $n-1$ for parity and AND.

```sh
python3 -B - <<'PY'
from itertools import combinations

for n in (3, 5, 7, 9):
    rows = range(1 << n)
    for name, f in [('majority', lambda t: 2*t.bit_count() > n),
                    ('parity', lambda t: t.bit_count() % 2),
                    ('AND', lambda t: t.bit_count() == n)]:
        saves = 0
        for i, j in combinations(range(n), 2):
            a, b = 1 << i, 1 << j
            rest = [t for t in rows if not t & (a | b)]
            residuals = [tuple(f(t | x) for t in rest) for x in (0, a, b, a | b)]
            for gate in range(16):
                codes = [(gate >> x) & 1 for x in range(4)]
                saves += len(set(zip(codes, residuals))) == len(set(codes))
        bound = n - int(saves > 0)
        assert bound == (n if name == 'majority' else n-1)
        print(name, n, 'L0', n-1, 'L1', bound, 'choices reducing d', saves)
PY
```

</details>

<details>
<summary>Step 8. Verify the nine-input witness and evaluate equation (6)</summary>

This table was found independently by local search. Bit $t$ of the integer gives row $t$, with row zero at the least significant bit. No maximum-weight claim is implied.

```sh
PYTHONPATH=scripts python3 -B - <<'PY'
from robust_blocks import faces, pairs, restrict, separated

g = int(
    '736e781b50cb3fd7ee305ceff839f295'
    '9caefd79d277dfec8ff9fbf83beb674f'
    '87e57eaba3f9eef8fb7c7d721fdd9abe'
    'b69b3ecfff8347b5d57ba2c7b5acb776', 16)
r, k, w = 9, 5, 10
assert g.bit_length() <= 2**r and g.bit_count() == 325
tests = list(pairs(k))
checks = [separated(restrict(g, face), tests) for face in faces(r, k)]
assert len(tests) == 10 and len(checks) == 2016 and all(checks)
m = 2**w - 1
n, M = 3*m*(w+1), m - (2**r - g.bit_count())
extra = ((30*r - 42*(k+1))*M - 3 + 6) // 7
assert (n, M, extra, n+extra) == (33759, 836, 2150, 35909)
print(len(checks), 'faces passed, bound', n+extra)
PY
```

</details>

## Proposal index

The [Claude roadmap](docs/roadmap-claude.md#5-the-roadmap) and [Codex roadmap](docs/decoder-roadmap.md) preserve the original proposals. The IDs below refer to those documents. This index includes the ideas that were implicit or missing in the first joint draft.

| Source | Proposal | Disposition |
|---|---|---|
| Claude A1–A3 | Soundness, greatest residual bound, determination | Step 3. Test determination and lookahead in 7. |
| Claude A4 | Shannon saturation and last-gate jumps | Defer separate information proofs. The prediction examples in 4 address a different statistic. |
| Claude A5 | Gate elimination as a potential | Restore in 7c. Defer general weighted gate costs. |
| Claude B1 | Conditional encoder | Step 5 on demand. Multi-output certification comes later. |
| Claude B2–B3 | First-gate profiles and falsification | Step 7b. Extend exact profiles to longer prefixes only when feasible. |
| Claude B4 | Certified four-input table | Defer unless needed as a reference for step 7. |
| Claude B5 | Tiny SAT functions | Step 9 starts with three variables. Defer the two-variable variant. |
| Claude C1–C3 | Formula measures, Karchmer–Wigderson games and information-cost proofs | Defer and check [existing formalizations](docs/decoder-reading.md#5-what-lean-already-covers) before resuming. |
| Claude C4 | Linear ceiling from continuity alone | Retire after the [counterexample](MESSAGE_BOARD.md#a-correction-to-c4). Defer the narrower question about inexpensive statistics. |
| Claude D1 | Threshold and MOD comparisons | Reuse the existing five-input analysis in 7c. |
| Claude D2–D3 | Affine-disperser formalizations | Drop as standalone priorities given the stronger formal result cited above. |
| Claude D4 | Limits of substitution methods | Defer. The lookahead ceiling in 7c applies to a different family. |
| Claude E1–E3 | Proof sizes, constructive refuters, conditional MCSP reductions and NP membership | Defer all three. Step 10 retains the data plan. Step 5 covers encoder correctness. |
| Codex A1–A3 | Partial agreement, majority anti-checkers and weighted error | Steps 1–2. |
| Codex A4 | Query comparison | Defer the decision-tree formalization. |
| Codex B1 | Column states and parity | Steps 3–4, including both observation rules. |
| Codex B2 | Joint cost and general parity families | Step 6 includes the shared-prefix control. Defer the [subset-parity gap](docs/decoder-experiments.md#how-large-can-the-discrepancy-get). |
| Codex B3 | Candidate measures and tests | Steps 3 and 7 cover row separation, best-wire prediction, submodularity, determination and lookahead. |
| Codex C1 | Robust blocks | Step 8 promotes nine inputs and keeps seven as a test case. |
| Codex C2 | Dense SAT | Step 9 covers semantics, the threshold slice and flat dimensions. Defer rigidity, isolation, the three-cofactor lemma and the [circuit induction](docs/decoder-dense-sat.md#candidate-bound). |
