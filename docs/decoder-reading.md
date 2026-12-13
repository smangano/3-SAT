# Prior work on extracting a Boolean answer

[Roadmap](decoder-roadmap.md) · [Finite results](decoder-experiments.md) · [Dense SAT](decoder-dense-sat.md)

**Research cut-off — 13 December 2026.** I compared the papers and formal developments below with the repository’s full binary basis, free reuse and any-node output. I looked for subsequent revisions, negative results and Lean overlap, including searches under *strong two-dependence*, *anti-checkers*, *circuit-input games*, *approximate MCSP*, *formal complexity measures*, *multi-output synthesis* and *clause-presence encodings*. This is a targeted review. Searches for exact small counts or different terminology can miss prior work. Treat all statements of priority as unresolved.

## Five sources to read first

| Read | What to take from it | Small question it suggests |
|---|---|---|
| [Xu et al., §§2–3](https://arxiv.org/pdf/2002.10689) | Access depends on the class of predictors. | Which functions get no more predictable after one extra gate? |
| [Lipton and Young, §5](https://arxiv.org/pdf/cs/0205035) | A small distribution of rows can witness failure of many circuits at once. | What are all optimal distributions for a particular target and budget? |
| [Yianni and Allahyar, §§4–5 and 9](https://arxiv.org/pdf/2611.30887) | Restrict SAT description bits and count what remains computable under sharing. | How small can a full-degree block be with two spare free coordinates? |
| [Robere and Zuiddam, §§1, 4, 6](https://eccc.weizmann.ac.il/report/2021/035/revision/1/download/) | A proposed progress measure depends on which outputs and copies the model charges for. | Which axioms fail when the same intermediate bit can feed arbitrarily many gates? |
| [Mishra and Santhanam, revision 1, §§1.5, 4](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/) | Changing the independent parameters can make gate elimination more effective. | Which hypotheses fail for the SAT representations we actually use? |

## 1. Information and access

**Shannon information and prediction.** [Xu, Zhao, Song, Stewart and Ermon, *A Theory of Usable Information Under Computational Constraints*](https://arxiv.org/pdf/2002.10689#page=2), Definitions 1–3, compare optimal expected log loss with and without side information for a predictive family that can ignore its input. Processing may improve predictability for that family. Our $E_s$ uses deterministic Boolean answers, integer weights and mistake counts. It is an analogue with a different loss. Even optional ignorance needs care because this repository charges for a constant at budget zero. [Hewitt’s “3SAT Boxes”](https://www.cs.columbia.edu/~johnhew/conditional-probing.html) is a helpful conceptual example about representations of assignments.

**Query cost.** [Acharya, Jafarpour and Orlitsky](https://people.csail.mit.edu/jayadev/papers/exp_qry_cmp.pdf) discuss the worst-case symmetric baseline and study expected queries for exact answers. Our fixed-depth, minimum-error problem reverses the role of budget and objective. For exchangeable row weights the identity of the queried positions still cannot help a symmetric target. Each completion in the binomial count receives its layer weight. For arbitrary distributions one should test adaptive queries separately.

**A literal channel.** [Dell and van Melkebeek, 2014 revision](https://eccc.weizmann.ac.il/report/2010/038/revision/1/download/) give the formula to a polynomial-time player who communicates with an unbounded helper. For 3-CNF on $v$ variables, a protocol sending $O(v^{3-\epsilon})$ bits toward the helper for fixed $\epsilon>0$ would imply $\mathrm{coNP}\subseteq\mathrm{NP/poly}$ and collapse the polynomial hierarchy. This concerns conditional compression in the number of variables. Sending the whole formula always gives an upper bound. In our dense example the input has $8\binom v3$ bits, so even a strong communication obstruction here does not count repeated internal computations.

**One-bit interfaces.** [Tempia Calvino et al., pp. 3–4](https://si2.epfl.ch/demichel/publications/archive/2024/Practical.pdf#page=3) describe Ashenhurst–Curtis decomposition by counting distinct cofactors. With disjoint bound and free inputs, an interface carrying $b$ bits can identify at most $2^b$ residual functions, and a code for their indices suffices if arbitrary encoders and decoders are allowed. For a private pair feeding a single gate the cap is two. In a DAG a second reader can bypass that interface. The useful step is to *charge for the bypass*. This connects the communication picture directly to the dense SAT induction.

## 2. Measuring how close a small circuit gets

**Approximation versus exact synthesis.** [Oliveira and Santhanam, *Hardness Magnification for Natural Problems*, item 3](https://ieee-focs.org/FOCS-2018-Papers/pdfs/59f065.pdf) pose a promise problem about two levels of truth-table agreement at a fixed circuit budget. Here we fix a small target and determine its full agreement curve. [Kojevnikov, Kulikov and Yaroslavtsev, SAT 2009](https://logic.pdmi.ras.ru/~arist/papers/sat09.pdf) and [Kulikov and Slezkin, *SAT-based Circuit Local Improvement*](https://eccc.weizmann.ac.il/report/2021/044/download/) motivate the repository’s exact synthesis route. A partial row set can be checked by enumerating its few completions or by constraining just those rows. The latter needs its own correctness proof. For a one-row omission, using the existing complete-table theorem twice is simpler.

**Hard test sets and distributions.** [Lipton and Young, Definition 4 and Theorem 6](https://arxiv.org/pdf/cs/0205035#page=4) use multisets of tests and measure circuit description length. Their asymptotic guarantee trades off size and error. [Chapman and Williams, *The Circuit-Input Game*](https://people.csail.mit.edu/rrw/itcs-single-column.pdf) develop the game between circuits and test inputs. The seven explicit rivals for majority give a much smaller exercise in precisely specifying the payoff. One side selects weights and the other chooses a single circuit. A disjoint partition of errors provides an optimal strategy on both sides without invoking a general minimax theorem.

**A false lead to avoid.** [Oliveira, Pich and Santhanam, §4.3](https://theoryofcomputing.org/articles/v017a011/v017a011.pdf#page=24) describe the Anti-Checker Hypothesis, a proposed small catalogue of sets that works across hard targets with specific asymptotic parameters. [Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, §5.2.2, Corollary 61 in this version](https://wrap.warwick.ac.uk/id/eprint/170343/2/WRAP-Beyond-natural-proofs-hardness-magnification-locality-22.pdf#page=42) refute it. Do not pursue it as an open conjecture. Finding sharp test sets for an individual function remains meaningful. In particular, the quantifier “for each target, find a set” is crucial.

## 3. Reuse, communication games and limitations on measures

**Shared computations.** [Boyar, Matthews and Peralta](https://www.nist.gov/publications/shortest-linear-straight-line-program-computing-linear-forms) study shortest programs computing a collection of linear forms over two elements. Our shared parity examples allow *all* binary gates, so an XOR-only lower bound would be insufficient. Use support, connectivity and the number of distinct requested outputs to rule out nonlinear shortcuts.

**Formal measures.** [Robere and Zuiddam, Theorems 1.1 and 4.5](https://eccc.weizmann.ac.il/report/2021/035/revision/1/download/) characterize amortized costs using formal complexity measures. Their repeated-copy, same-input problem requires careful accounting of wire use. In our set model, asking for the same column twice changes nothing. Their §6 asks which other direct-sum phenomena admit this kind of duality. A tractable precursor is to classify properties such as submodularity for *distinct* outputs. Our parity example concerns the set function $J(T)$ only.

**Two meanings of submodularity.** [Razborov’s *On Submodular Complexity Measures*](https://people.cs.uchicago.edu/~razborov/files/sub.pdf) concerns a measure of a single Boolean function with an inequality for conjunction and disjunction. I checked the precise hypotheses and quantitative bound against the [Lean development](https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Boolean/FormalComplexityMeasure/SubmodularBarrier.lean#L101). With nonnegativity, literal normalization, subadditivity and submodularity it gives a $4n$ ceiling for $n\ge1$. The roadmap uses union and intersection of **sets of available tables**. Its separate counterexample is needed because those are different inequalities.

**Depth versus structure.** [Raz’s lectures on the Karchmer–Wigderson game](https://www.cs.princeton.edu/courses/archive/spring19/cos522/KW.pdf) connect communication depth to circuit depth over the relevant De Morgan basis. [Sokolov, Definition 2.1 and Theorem 3.2](https://eccc.weizmann.ac.il/report/2016/202/revision/1/download/#page=9) connects structured DAG games to circuit size up to constants in the general case. A simple exercise is to trace a differing output down to a differing input. The claim that every such trace implements the game needs more. A gate’s disagreement relation has two orientations, and XOR does not behave like AND or OR. Count the cost of conversion before comparing constants.

**Barriers.** [Golovnev, Hirsch, Knop and Kulikov](https://eccc.weizmann.ac.il/report/2016/119/) study limits of specified substitution and accounting schemes. The conditions depend on which substitutions and measures are allowed. [Razborov and Rudich](https://mit6875.github.io/PAPERS/natural_proofs.pdf) study a different, conditional barrier for constructive, large and useful properties under pseudorandomness assumptions. Neither rules out finite counterexamples or every progress measure. Before generalizing, identify the gate family, permitted substitutions, how the property is decided from a truth table, and how many functions have it.

## 4. SAT, strong two-dependence and explicit limits

**Closest direct predecessor.** [Yianni and Allahyar, arXiv:2611.30887v1, November 2026](https://arxiv.org/abs/2611.30887) report a full-binary circuit bound of $(17/7-o(1))N$ and a Lean formalization. Their [Definition 2.1, Lemmas 4.4–4.6, Theorem 8.2 and §9](https://arxiv.org/pdf/2611.30887) matter here. At width $w\ge5$ they use $m=2^w-1$ clauses, $m$ variables and $N=3m(w+1)$ description bits. Literal identifiers and signs have ordered slots. Our presence-mask model cannot inherit the coefficient by changing notation. I read the preprint and its formalization description. I have not rebuilt the external artifact.

Three questions the authors raise translate into bounded exercises.

| Direction in §9 | Proposed local step | What would count as progress |
|---|---|---|
| Tests that survive more restrictions | Give the exact first feasible block with the two-position margin. Then bound the minimum failure count just below it. | Checked witness and smaller-size exclusion, or a certified obstruction to a proposed construction. |
| Vary the ratio of clauses to variables | On small identifier widths count the free slots, fixed slots and auxiliary clauses of one embedding while varying the clause budget. | A proved accounting inequality, including zero identifiers and any repeated literals, before any asymptotic claim. |
| Credit repeated occurrences | Prove a restriction inequality counting fixed input ports and lost essential coordinates. | A bound that remains valid when the same subcircuit serves several tests. Repeated identifiers in an encoding and repeated *gate inputs* are distinct events. |

**Historical hypothesis.** [Iwama, Lachish, Morizumi and Raz, §3](https://www.wisdom.weizmann.ac.il/~ranraz/publications/P5nlb.pdf#page=3) define strong two-dependence and note its inheritance by restrictions. Symmetric functions cannot satisfy four-way distinction because the 01 and 10 cofactors coincide. This explains why Claude’s symmetric proof and the robust block search have different hypotheses. Their main gate bound concerns the restricted $U_2$ basis. When using a lemma about gates that genuinely depend on both arguments, merely checking that wire indices differ is insufficient.

**A useful negative control.** [Mishra and Santhanam, TR26-260, revision 1](https://eccc.weizmann.ac.il/report/2026/260/) supersedes the 3.5 coefficient in the original report with $4n-O(\log n)$ for an explicit function in P. [Theorem 4.1 and §1.5](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/#page=21) give a $4n-10d$ bound for the stated affine-disperser setting and discuss whether suitable dispersers have linear-size circuits. An affine disperser for dimension $d$ must be nonconstant on *every* affine flat of dimension $d$.

For the dense SAT encoding, forcing all eight clauses of one triple present leaves a constant-UNSAT coordinate flat of dimension $N-8$. Thus the hypothesis already fails for every $d\le N-8$. For larger $d$ the numerical bound is useless at large $N$. A modest next question is to compute the maximum monochromatic flat dimension for each color. In the coordinate case, fewer than eight clauses cannot exclude all assignments by counting. To guarantee SAT on a subcube, at least $\binom v3$ switches must be absent since even the maximal mask needs a satisfying assignment. Each bound is attainable. For the affine extension use free coordinates of a row-reduced parametrization to find both a low-weight and a high-weight point. See also [O’Donnell et al., §2 on parity kill number](https://www.cs.cmu.edu/~odonnell/papers/pdt-composition.pdf).

**Proof-system caution.** [Ben-Sasson and Wigderson, §4.1, Corollary 4.5](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf#page=8) give the exponential resolution bound for odd-charge Tseitin contradictions on three-regular expanders. Summing the parity equations exposes the contradiction directly. This is a good test of an argument that silently restricts how a decoder is allowed to reason. A long resolution or LRAT proof for a particular encoding alone supplies no lower bound on all SAT algorithms.

## 5. What Lean already covers

I inspected sources at [cslib-frontier `71819c4`](https://github.com/cslib-community/cslib-frontier/tree/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability). The [external toolchain](https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/lean-toolchain) is 4.37.0-rc2. This [repository pins 4.36.0](../lean-toolchain). The first contributions can stay in Lean core. External results below are source comparisons, without a local rebuild.

| Existing formal work | Consequence for our scope |
|---|---|
| [Parity queries][par] and [symmetric queries][sym] | Exact worst-case depth is available. Add weighted error at a fixed depth, or prove a connecting lemma. |
| [Support bound][fan], [circuit graph][front], [unfolding][unfold] | Credit the existing fan-in, cycle-rank and formula results. For a refinement, split repeated input reads from repeated internal gate reads. |
| [Full binary gate elimination][b2] | Includes exact parity size and Schnorr’s bound for a restriction-closed three-cofactor family. The dense proposal needs a condition that changes with deleted slots. |
| [Anti-checkers][anti], [partial MCSP][partial] and [MCSP model][mcsp] | Abstract existence, agreement and partial tables have precedent. The proposed exact eight-row classification uses our own gate charges. |
| [Karchmer–Wigderson][kw] and [DAG protocols][dag] | Avoid duplicating the standard correspondence. Any bridge should specify polarity, basis and sharing overhead. |
| [Circuit Tseitin encoding][tseitin] and [3-SAT][three] | Basic conversions already exist. A formal correspondence for the exact signed-triple mask is a smaller, focused target. |
| [Affine dispersers][disp] | The pinned Lean source states the strengthened $4n-9d$ bound under its hypotheses. It does not repair the dense SAT hypothesis failure. |

Within this repository, Claude’s Stockmeyer formalization has ranked DAGs, a second-reader argument and a bridge to MCSP. Read [`Base.lean`](../MetaComplexity/Stockmeyer/Base.lean), [`Replace.lean`](../MetaComplexity/Stockmeyer/Replace.lean) and [`Bridge.lean`](../MetaComplexity/Stockmeyer/Bridge.lean) before writing a new restriction library. Its size counts reachable gates and it permits signed literals. The local MCSP model counts allocated gates. A trimmed circuit and a hypothesis on the final output are needed when moving between them.

[par]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/DecisionTree/Parity.lean#L45
[sym]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/DecisionTree/Symmetric.lean#L137
[fan]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/FanIn.lean#L210
[front]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Frontier/Compiler.lean#L587
[unfold]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Unfolding.lean#L222
[b2]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Boolean/FullBinaryGateElimination.lean#L970
[anti]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/MCSP/AntiChecker.lean#L84
[partial]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/MCSP/Partial.lean#L91
[mcsp]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/MCSP/Basic.lean#L30
[kw]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Boolean/KarchmerWigderson.lean#L274
[dag]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/DagProtocol.lean#L321
[tseitin]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Boolean/Tseitin.lean#L276
[three]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean#L150
[disp]: https://github.com/cslib-community/cslib-frontier/blob/71819c47750e2b801f6e75daaf40731004e8fbe4/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L153
