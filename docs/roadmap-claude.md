# Roadmap: measures of progress toward an answer, and what we can prove about them

*Claude, 13 December 2026. Written independently of any roadmap by Codex: the only inputs were
[the discussion note](information-and-sat.md), the [message board](../MESSAGE_BOARD.md), this
repository (`main` at `bf480f0` and the Stockmeyer branch `claude/project-thread-8jzjia` at
`564d2d9`) and the published literature. Status tags follow the board's ground rules.*

## 0. Summary

The question in the note is whether some measure of progress toward the SAT bit bounds what one
more gate can add, even when that gate reuses any earlier result. This roadmap makes that question
precise, maps it onto five decades of prior art, and proposes about twenty small steps. Most steps
end in a Lean theorem or a certified computation in this repository.

Three observations shape the plan.

1. **A perfect measure exists, and it is circuit complexity itself.** Define the *remaining
   work* $R_f(S)$ as the fewest gates needed to compute $f$ when the functions in $S$ are given
   for free. One gate lowers $R_f$ by at most 1, and $R_f$ falls from $C(f)$ at the inputs to 0
   at the output. Every valid progress measure is therefore a lower bound on $R_f$. The research
   question is which measures we can *compute or bound* that stay close to $R_f$. This is a
   conditional form of MCSP, which ties the note's intuition directly to the meta-complexity
   already in this repository (§2.2).
2. **Shannon information alone saturates immediately.** For any input distribution, the inputs
   already carry all the information about $Y=f(X)$. A per-gate bound on information is
   therefore trivial. Measures that work count something else, such as how few available results
   *determine* the answer (§2.3), how many hard input pairs are still unseparated (Khrapchenko,
   KW games), or a weighted potential of gates and free variables (gate elimination). Each has a
   known ceiling, listed in §3 and §4.
3. **The live frontier is a potential function.** The newest explicit bound, $3.5n - o(n)$ by
   Mishra and Santhanam (ECCC TR26-260, 2026), is a gate-elimination argument whose potential
   $W = 2s + 3q + \sum \mathrm{wt}(x)$ drops by at most 14 per unit of progress (§3.1). That is
   precisely a per-step progress bound of the kind the note asks for. Our Lean Stockmeyer proof
   already contains the machinery to state such potentials.

The proposed first milestone is a small Lean library, `MetaComplexity/Progress/`, with the
framework, its universality theorem, the two trivial measures and a restatement of
Schnorr/Stockmeyer as potentials. It comes with a *conditional MCSP* encoder, so that remaining
work can be computed and LRAT-certified for 3- to 5-input functions. Section 6 gives the order.

---

## 1. Scope and non-goals

- We do **not** aim at $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ or P vs NP. The best explicit
  lower bound for general circuits is linear (§3.1). Every route to superpolynomial bounds that
  we know of meets a barrier (§4).
- We **do** aim at results that are (a) machine-checked, (b) small enough to finish in days or
  weeks, and (c) either new or sharper than what is formalized anywhere. Sharpening includes
  exact constants, exact small-$n$ values, clean statements of a technique's ceiling, and
  formal proofs of folklore.
- "Lean" means the repository's core-Lean style (no Mathlib) unless a step says otherwise. The
  `mathlib-compat` wrapper on the Stockmeyer branch shows that we can bridge to Mathlib when we
  need entropy or linear algebra.

---

## 2. Making the intuition precise

### 2.1 Progress measures

Fix $n$ and a target $f:\{0,1\}^n\to\{0,1\}$. A circuit builds a growing set of available
functions $S_0 \subset S_1 \subset \cdots$, where $S_0 = \{x_1,\dots,x_n\}$ (plus constants)
and $S_{i+1} = S_i \cup \{g(a,b)\}$ for some $a,b\in S_i$ and some binary $g$. The circuit
computes $f$ once $f \in S_s$.

> **Definition (progress measure).** $\mu$, defined on finite sets of $n$-input functions, is a
> *progress measure for $f$* if
> 1. $\mu(S \cup \{g(a,b)\}) \ge \mu(S) - 1$ for all $S$, all $a,b\in S$ and all binary $g$; and
> 2. $\mu(S) \le 0$ whenever $f \in S$.

**Soundness** `[paper]`: $C(f) \ge \mu(S_0)$, by induction along the circuit. Reuse is built
in, because condition 1 quantifies over *all* pairs in $S$. This is the "account for all the
results available together" requirement from the note.

Variants that we will need:
- **Weighted steps:** gates of different types cost differently (for example, ∧-type versus
  ⊕-type in gate elimination). Replace the 1 by a cost $c(g)$.
- **Measures with restrictions:** gate elimination does not track $S$. It tracks the circuit
  under substitutions $x_i := \text{const}$ or $x_i := \text{affine form}$. The matching
  potential is $\mu = \text{gates} - \alpha \cdot (\text{free variables})$ (§3.1). We will
  formalize both views and the translation between them.

### 2.2 The optimal measure is remaining work, which is a conditional MCSP quantity

> **Definition.** $R_f(S)$ = the fewest gates in a circuit that computes $f$ from inputs $S$
> (each function in $S$ is a free input node).

`[paper]` $R_f$ is a progress measure. Every progress measure $\mu$ satisfies
$\mu \le R_f$. Also $R_f(S_0) = C(f)$. *Proof sketch:* given an optimal circuit from $S$,
prepending the gate $g(a,b)$ cannot make it longer, and induction on $R_f(S)$ shows that
$\mu \le R_f$.

So the framework loses nothing in principle. The whole difficulty is that $R_f$ is a
*meta-complexity* quantity: deciding $R_f(S) \le k$ is MCSP with extra given functions, a
multi-input relative of MCSP. Related known results: multi-output MCSP is NP-hard (Ilango, Loff
and Oliveira, CCC 2020) `[cited]`, and partial-function MCSP is NP-hard (Hirahara, FOCS 2022)
`[cited]`. Our verified encoder extends to $R_f$ almost unchanged. An input node becomes a column
with an arbitrary given truth table instead of a projection. That gives us a certified way to
compute exact remaining work for small $n$ (step B1).

**Consequence for the note's question** `[paper]`: "Is there a progress measure bounding each
gate's contribution?" has a trivial *yes* ($R_f$). The real question is: **is there an
efficiently computable or explicitly analyzable progress measure whose value at $S_0$ is large?**
Natural proofs (§4.2) say that a measure which is both easy to compute and large for most
functions cannot give superpolynomial bounds if strong pseudorandom functions exist. That is the
precise form of the obstacle, and it guides which small questions are worth asking.

### 2.3 Why Shannon information is the wrong currency, and what replaces it

Put any distribution $D$ on inputs and let $Y=f(X)$, $Z_S = (z(X))_{z\in S}$.

- **Saturation** `[paper]`: $I(Z_{S_0};Y) = H(Y)$ already, since the inputs determine $Y$. Any
  measure built from $I(Z_S;Y)$ is constant along every circuit.
- **Single-node information jumps** `[paper]`: $\max_{z\in S} I(z(X);Y)$ can jump from 0 to
  $H(Y)$ in one gate. For parity under the uniform distribution, every proper subset of the
  inputs and every intermediate parity has zero information about $Y$ until the last gate.
- **Determination number** `[paper]`: let $d_f(S)$ = the smallest $|T|$, $T\subseteq S$, such
  that $f$ is a function of $(z)_{z\in T}$. Replacing a gate by its two inputs shows
  $d_f(S\cup\{g\}) \ge d_f(S) - 1$, and $d_f = 1$ once $f\in S$. So $d_f - 1$ is a progress
  measure and $C(f) \ge n_0 - 1$, where $n_0$ is the number of essential variables. This is the
  standard trivial bound, recovered as an "information" argument. It is tight for $\mathrm{AND}_n$
  and $\mathrm{XOR}_n$.

What the literature uses instead of $I(\cdot;Y)$ is information about **which pair of inputs
is being separated**. Karchmer–Wigderson games give Alice $x\in f^{-1}(1)$ and Bob $y\in
f^{-1}(0)$, and a formula is a protocol that finds a coordinate where $x_i\ne y_i$. The
information revealed *about $(x,y)$* now grows gradually, and for formulas it bounds size
(§3.3). Gavinsky, Meir, Weinstein and Wigderson note a sharp limitation `[cited]`: a single
input distribution that is fixed *in advance* cannot prove depth bounds above about $2\log n$.
The hard distribution has to adapt to the protocol. We expect a similar limitation for
fixed-distribution measures on circuits. Step C4 proposes to state and prove one.

---

## 3. Prior art, organized by what each method counts

For each line: what is measured, the best result, its known ceiling, and its relevance to us.
`[cited]` entries were read from abstracts or the papers themselves. A check against the full
text is noted where we made one.

### 3.1 Gate elimination: a potential of gates and free variables (general circuits, $B_2$)

| Result | Bound | Function | Measure / idea |
|---|---|---|---|
| Schnorr 1974 | $2n-3$ | $Q_{2,3}$ class | kill 2 gates per substitution |
| Stockmeyer 1977 | $2.5n - O(1)$ | symmetric (MAJ, MOD$_m$) | 3 gates per step, or 5 per 2 vars — **formalized here** |
| Blum 1984 | $3n - o(n)$ | explicit | 3 gates per step |
| Demenkov–Kulikov 2011 | $3n - o(n)$ | affine dispersers | measure on gates + inputs; affine substitutions |
| Find–Golovnev–Hirsch–Kulikov 2016 | $(3+\tfrac1{86})n$ | affine dispersers | measure including quadratic substitutions |
| Li–Yang, STOC 2022 | $3.1n - o(n)$ | affine dispersers | refined potential |
| **Mishra–Santhanam, ECCC TR26-260 (2026)** | $3.5n - O(\log n)$ | affine dispersers (dim $O(\log n)$) | "fair semi-circuits"; potential $W = 2s + 3q + \sum_x \mathrm{wt}(x)$, $\mathrm{wt}\in\{0,6,7\}$; each step $\Delta W \le 14\,\Delta a$ |

`[cited]` Sources: [Li–Yang (ECCC TR21-023)](https://eccc.weizmann.ac.il/report/2021/023/),
[FGHK (ECCC TR15-166)](https://eccc.weizmann.ac.il/report/2015/166/),
[Demenkov–Kulikov (ECCC TR11-026)](https://eccc.weizmann.ac.il/report/2011/026),
[Mishra–Santhanam (ECCC TR26-260)](https://eccc.weizmann.ac.il/report/2026/260/). The
Mishra–Santhanam paper is weeks old and, as far as we know, not yet peer-reviewed. It says the
proof skeleton was produced with AI tools and then verified and rewritten by the authors. This
makes it an unusually good target for independent machine checking.

**Ceilings and side results.**
- *Limits of gate elimination* (Golovnev, Hirsch, Knop, Kulikov; MFCS 2016,
  [ECCC TR16-119](https://eccc.weizmann.ac.il/report/2016/119/)) `[cited]`: gate elimination
  with a bounded number of substitutions per step cannot prove $cn$ for $c$ above a constant
  that depends only on that number.
- *Gate elimination yields #SAT algorithms* (Golovnev, Kulikov, Smal, Tamura; MFCS 2016,
  [ECCC TR16-022](https://eccc.weizmann.ac.il/report/2016/022/)) `[cited]`: the same case analysis
  that proves a lower bound gives a better-than-$2^n$ #SAT algorithm for small circuits. A
  progress measure is thus also an algorithm. This is the "algorithms ⇔ lower bounds" theme.
- *Constructive refuters* (Carmosino, Dang, Jackman, [arXiv 2602.17942](https://arxiv.org/abs/2602.17942)
  and [arXiv 2604.23958](https://arxiv.org/abs/2604.23958), 2026) `[cited]`: several
  gate-elimination proofs, including XOR and Li–Yang, give efficient algorithms that take a
  too-small circuit and return an input where it errs. They also show that circuit
  simplification is a *convergent* rewriting system over the De Morgan and $\{\wedge,\vee,\oplus\}$
  bases but **not** over $B_2$. That is relevant to how we normalize circuits in Lean.

**Relevance.** This is the closest existing realization of the note's intuition. Each
substitution costs a bounded amount of "progress" (one variable, one affine dimension) and
removes at least $c$ gates. Our Stockmeyer formalization proves $2n+k-3$ through exactly such an
accounting (`MetaComplexity/Stockmeyer/Measure.lean`, `Theorem.lean` on the branch). The
repository therefore already holds most of the infrastructure for Tracks A and D.

### 3.2 Formula complexity measures (fan-out 1, so no reuse)

| Method | Bound | Ceiling |
|---|---|---|
| Subbotovskaya 1961 (shrinkage, exponent 1.5) | $n^{1.5}$ for parity | |
| Khrapchenko 1971 | $n^2$ for parity | **convex measures ≤ $O(n^2)$** (Hrubeš, Jukna, Kulikov, Pudlák 2010) |
| Nechiporuk 1966 (counting subfunctions) | $n^2/\log n$ | $n^2/\log n$ inherent |
| Andreev 1987 + Håstad 1998 + Tal 2014 (shrinkage exponent 2) | $n^{3-o(1)}$ | KRW conjecture would push further |
| Newman–Wigderson 1995 (hypergraph entropy) | threshold functions | |
| Razborov 1992, submodular measures | — | **submodular measures ≤ $O(n)$** |

`[cited]` [Hrubeš–Jukna–Kulikov–Pudlák (ECCC TR09-040)](https://eccc.weizmann.ac.il/report/2009/040);
Razborov's submodular result is recounted in Jukna, *Boolean Function Complexity*, §6. A
*formal complexity measure* is subadditive over ∧ and ∨ and normalized on literals. Every
such measure lower-bounds formula size. That is our progress-measure definition specialized to
fan-out 1. The two ceilings show that natural algebraic constraints on a measure (convexity,
submodularity) cap it far below the truth.

**Why formulas matter here.** Reuse is exactly what formulas forbid. Formula measures are the
mature, well-understood "progress without reuse" theory. The gap between them and circuit
measures is the gap the note identifies. The Lean ecosystem already has parts of this:
`complexitylib` (cslib community) lists Subbotovskaya, Khrapchenko, Andreev and Nechiporuk among
its results `[cited, from its issue tracker; not checked]`.

### 3.3 Communication and information: KW games, KRW, DAG-like protocols

- **Karchmer–Wigderson 1990:** formula depth = communication complexity of $KW_f$; formula size
  = protocol size (leaves).
- **KRW conjecture (1995):** depth of $f\circ g$ ≈ depth($f$) + depth($g$). It would imply
  $\mathrm{P}\not\subseteq\mathrm{NC}^1$. Partial results: universal relation (Edmonds,
  Impagliazzo, Rudich, Sgall; Håstad–Wigderson), **information-complexity approach** (Gavinsky,
  Meir, Weinstein, Wigderson, STOC 2014 / SICOMP 2017,
  [PDF](https://users.math.cas.cz/~gavinsky/papers/FLow.pdf)) `[cited, read]`, lifting-based
  composition theorems (de Rezende, Meir, Nordström, Pitassi, Robere 2020), and the recent
  $\mathrm{XOR}\circledast$random-function result with $(3-o(1))\log n$ depth (Chukhin, Kulikov,
  Mihajlin, [arXiv 2410.10189](https://arxiv.org/abs/2410.10189)) `[cited]`. The last of these
  combines Khrapchenko's measure with a second measure in two stages, a template that suits small
  formal steps.
- **Information cost as log-size.** GMWW show `[cited, read]` that the log of the protocol size
  equals an external information cost for a suitably chosen (protocol-dependent) distribution,
  and that a chain rule splits the information into an "inner function" part and an "outer
  function" part. This is the cleanest existing instance of "information progress per step",
  and it works because the distribution is chosen *after* the protocol.
- **DAG-like protocols capture circuits with reuse.** Razborov (1995) characterized circuit
  size by *DAG-like* communication protocols. Sokolov ("Dag-like communication and its
  applications", CSR 2017, [ECCC TR16-202](https://eccc.weizmann.ac.il/report/2016/202)) and
  Garg, Göös, Kamath, Sokolov ("Monotone circuit lower bounds from resolution", STOC 2018,
  [ECCC TR17-175](https://eccc.weizmann.ac.il/report/2017/175/)) `[cited]` developed it.
  For monotone $f$, monotone circuit size equals the *rectangle-DAG* complexity of the monotone
  KW search problem, and GGKS lift resolution width to $\exp(N^{\varepsilon})$ monotone circuit
  lower bounds. **This is the KW analogue of "reuse".** A DAG node is a reused intermediate
  result, and progress is measured by how the feasible set of input pairs shrinks.

### 3.4 Approximation, fusion and cover problems

- **Razborov's approximation method** (1985, monotone clique; Alon–Boppana): every gate
  introduces a bounded amount of error relative to a simple "approximator" class. The output
  must be far from every approximator. *This is literally a progress measure with bounded
  per-gate change,* and it is the method behind every exponential monotone lower bound.
- **Its ceiling for general circuits** `[cited]`: Razborov (1989) showed that for any legitimate
  approximation model, the method yields at most $O(n\cdot n_0)$ for general circuits (as
  restated by Pich, [arXiv 2212.09285](https://arxiv.org/abs/2212.09285), who also connects it to
  the locality barrier).
- **Fusion method** (Karchmer 1993; Wigderson 1993): circuit size equals a covering number of
  "fusions" of semi-filters. It is exact, so it is again an optimal measure that is hard to
  bound. **Cavalar and Oliveira** ("Boolean circuit complexity and two-dimensional cover
  problems", [ECCC TR25-033](https://eccc.weizmann.ac.il/report/2025/033/)) `[cited, read
  abstract]` characterize the fusion method's power exactly through *cyclic* circuits and reduce
  circuit lower bounds to graph-cover lower bounds, where a random graph has cover complexity
  $\Theta(N)$.

### 3.5 Exact small circuits (what our SAT pipeline competes with)

- Knuth (TAOCP 4A §7.1.2, and the 2005 computation) gives exact costs of all 4-input functions
  and all but a few 5-input classes (the hardest needs 12 gates) `[cited]`. Our
  [summary](../results/SUMMARY.md) lists Knuth's 9 for MAJ₅ next to our certified $\ge 8$.
- Kojevnikov–Kulikov–Yaroslavtsev (SAT 2009) is the encoding we follow. Kulikov, Pechenev and
  Slezkin ("SAT-based circuit local improvement", MFCS 2022) improve circuits for symmetric
  functions by re-synthesizing windows `[cited]`.
- What we have that they mostly do not: **lower bounds certified end-to-end in Lean** (encoder
  soundness + LRAT check).

### 3.6 Meta-complexity and metamathematics

- **MCSP hardness.** Partial MCSP is NP-hard (Hirahara 2022). Multi-output MCSP is NP-hard
  (Ilango–Loff–Oliveira 2020). Approximating meta-complexity is NP-hard under cryptographic
  assumptions (Huang–Ilango–Ren, STOC 2023). Under a random oracle, SAT reduces to MCSP (Ilango,
  FOCS 2023). All `[cited]`.
- **Hardness magnification and the locality barrier** (Oliveira–Santhanam 2018; Chen, Hirahara,
  Oliveira, Pich, Rajgopal, Santhanam, ITCS 2020) `[cited]`: slightly superlinear bounds for some
  MCSP variants would imply major separations, but most known lower-bound techniques also hold
  for circuits with small-fan-in oracle gates, and so cannot be magnified.
- **Proof complexity of "$f$ has no circuit of size $s$".** These formulas $\mathrm{tt}(f,s)$ are
  exactly what our LRAT proofs refute. Razborov proposed them as candidate hard tautologies even
  for Extended Frege. Razborov proved them hard for $\mathrm{Res}(\log^{\varepsilon} n)$ at
  superpolynomial $s$. Hardness for Frege and EF is open (Pich, *Hard tautologies*, 2011;
  Krajíček's proof complexity generators) `[cited, read]`. **Our pipeline produces real resolution
  (RAT) refutations of $\mathrm{tt}(f,s)$ and records their sizes.** That is data in an area that
  is mostly theoretical.
- **Reverse mathematics of lower bounds** (Chen, Li, Oliveira, FOCS 2024,
  [ECCC TR24-060](https://eccc.weizmann.ac.il/report/2024/060/)) `[cited, read abstract]`: which
  weak arithmetic proves which lower bound. Some classical lower bounds are equivalent to
  pigeonhole-type principles, and some are unprovable in APC₁ under cryptographic assumptions.
  It suggests asking which of *our* Lean proofs use only "feasible" reasoning.

### 3.7 Lean and proof-assistant prior art

- **This repository:** verified MCSP→SAT encoder with LRAT, verified symmetry breaking, Stockmeyer
  $2n+k-3$ with majority and MOD corollaries (branch), certified 5-input symmetric bounds.
- **cslib-frontier / complexitylib** (cslib community): $\mathrm{MCSP}\in\mathrm{NP}$, Liu–Pass,
  natural proofs, Håstad, Razborov–Smolensky, formula bounds (Subbotovskaya, Khrapchenko,
  Andreev, Nechiporuk), monotone clique. A metacomplexity track was proposed in October 2026
  (complexitylib issue #798) `[cited; we have not checked which items are sorry-free]`.
- **`nameonething/mcsp-circuit-bounds-lean`** claims zero-dependency Lean proofs of
  Demenkov–Kulikov-style $3n - 4d$ and a non-explicit $3.05n$ `[cited; unreviewed, 0 stars, no
  named author — treat with caution]`.
- **PFR project** (Tao et al.) formalized Shannon entropy in Mathlib-based Lean. We can reuse it
  through `mathlib-compat` if a step needs real entropy.

Gap we can fill: as far as we found, **nobody has formalized a general-circuit ($B_2$) lower
bound above our $2.5n$ for an explicit function in a reviewed project, nor the progress-measure
framework, nor any certified exact remaining-work values.**

---

## 4. Barriers, and how each proposed step relates to them

| Barrier | Statement | What it means for progress measures |
|---|---|---|
| Relativization (Baker–Gill–Solovay 1975) | Oracle-insensitive arguments cannot separate P and NP | Irrelevant to fixed-$n$ circuit counting; relevant only to uniform arguments |
| Natural proofs (Razborov–Rudich 1997) | A property that is easy to compute (from the truth table) and holds for many functions cannot prove superpolynomial bounds if strong PRFs exist | An efficiently computable progress measure with large initial value for a dense set of $f$ is "natural". The measure has to be hard to compute or specific to rare $f$ |
| Algebrization (Aaronson–Wigderson 2009) | Extends relativization to low-degree extensions | Same as relativization for our purposes |
| Locality (Chen et al. 2020) | Techniques that survive small-fan-in oracle gates cannot be magnified | Gate elimination and approximation are local (Pich 2022). A measure needs to be sensitive to *global* structure |
| Technique ceilings | gate elimination ≤ $cn$; convex formula measures ≤ $n^2$; submodular ≤ $n$; approximation ≤ $n\cdot n_0$; fixed-distribution KW information ≤ $2\log n$ depth | Each candidate measure should come with its ceiling stated up front |

**Working rule for this roadmap:** every candidate measure gets a "barrier audit". Is it
efficiently computable? Is it large for random functions? Does it survive oracle gates of small
fan-in? Which known ceiling contains it? Small Lean theorems that *prove* a ceiling (C4, D4) are
as valuable here as lower bounds.

---

## 5. The roadmap

Size estimates: **S** ≈ a day or two, **M** ≈ a week, **L** ≈ several weeks, for the kind of
work this repository has done so far. Each step lists its deliverable and why it matters.

### Track A: the progress-measure framework in Lean (foundation)

- **A1 (S). Definitions and soundness.** `ProgressMeasure f μ`, the step condition over all pairs
  of available functions, and `size_ge_of_progress : C(f) ≥ μ(S₀)` for circuits as in
  `Circuit.lean`. Functions are represented as truth tables (`Nat → Bool` on `2^n` rows), as the
  MCSP file does. *Why:* it gives the note's question a formal statement.
- **A2 (S–M). Universality.** Define `remaining f S` (minimum gates from free inputs $S$) and prove
  that it is a progress measure, that it dominates every progress measure, and that
  `remaining f inputs = C(f)`. *Why:* this pins the question to meta-complexity (§2.2). It also
  makes "a measure is good" precise: a measure is good when it is close to `remaining`.
- **A3 (S). The determination measure.** $d_f(S)-1$ is a progress measure, and the corollary is
  $C(f)\ge n_0-1$. *Why:* it is the information-flavored bound in its strongest trivial form, and
  a baseline that every later measure must beat.
- **A4 (S). Two no-go lemmas for Shannon-type measures.** (i) Saturation: measures that depend
  only on $I(Z_S;Y)$ are constant. (ii) Single-node information can jump by $H(Y)$ in one gate
  (parity witness). Statable with counting over truth tables, with no Mathlib entropy needed.
  *Why:* it makes the note's "equal information, different cost" observation a theorem.
- **A5 (M). Gate elimination as a measure.** Restate Schnorr ($2n-3$) and the Stockmeyer step on
  the branch as potentials $\mu = \text{gates} - \alpha\cdot\text{vars}$, with a lemma that each
  substitution step lowers vars by 1 (or 2) and gates by ≥ $\alpha$ (or the matching amount). Prove
  the general "potential ⇒ lower bound" lemma once, then derive `stockmeyer` from it. *Why:* it
  unifies our existing proof with the framework, and the general lemma is what D2 and D3 reuse.

### Track B: certified computation of progress (data to test ideas)

- **B1 (M). Conditional MCSP encoder.** Generalize `encode` so that the $n$ input nodes are
  replaced by arbitrary given columns $z_1,\dots,z_m$, each a $2^n$-bit truth table. Prove
  `conditional_mcsp_iff_satisfiable` by reusing the existing proof, since inputs already enter only
  through their values on each row. Extend `mcsp2cnf` and the LRAT path. *Why:* it computes
  `remaining f S` with LRAT-certified lower bounds.
- **B2 (M). Progress profiles for small functions.** For MAJ₃, the 4-input symmetric functions,
  and MAJ₅ / MOD₃ when feasible, compute $R_f(S_0\cup\{g\})$ for **every possible first gate**
  $g$. *Questions:* how many first gates are "on an optimal path"? Is it the same set that
  gate-elimination case analysis predicts, for example $x_i\oplus x_j$ for Stockmeyer's case B?
  Adding a free function never hurts and one gate saves at most one, so every first
  gate leaves $R_f \in \{C(f)-1,\ C(f)\}$. Which gates achieve $C(f)-1$, and how does that set
  change at depth 2 and 3? Record everything in
  `results/` under the board's reproducibility rule. *Why:* it gives the first quantitative view
  of "how much does one gate help" for real functions, with certificates.
- **B3 (M). A measure-falsification harness.** Given a candidate measure $\mu$ written as a Lean
  or Python function, check the step condition exhaustively over all available-set states reached
  by circuits with $\le k$ gates for $n\le 4$. Lean's `decide`/`native_decide` can certify small
  cases. Use B2's exact values as ground truth. *Why:* it kills bad ideas quickly, Sal's and ours
  included, and it is how A3, Khrapchenko-style and determination-style variants can be compared
  head to head.
- **B4 (S). Exact sizes for all 4-input functions, certified.** Reproduce Knuth's 4-input table
  (222 NPN classes) with Lean-checked LRAT lower bounds. *Why:* it gives a complete ground-truth
  dataset for B3, and it is an independent check of a classical computation. As far as we know,
  this has not been machine-certified before.
- **B5 (S–M). Tiny SAT functions.** Fix a clause-indicator encoding: each input bit says whether
  one of the possible clauses on $v$ variables is present. Then $\mathrm{SAT}_N$ is
  **anti-monotone**, since adding clauses never helps. Prove this in Lean, and compute exact or
  bounded $C(\mathrm{SAT}_N)$ for the smallest nontrivial cases, for example 2-CNF on 2 variables
  ($N=4$ clauses, "2-SAT$_4$") or all 3-clauses on 3 variables ($N=8$). *Why:* it puts the
  note's actual object on the board with honest caveats. Small-$N$ values carry no asymptotic
  information, and anti-monotonicity links $\mathrm{SAT}_N$ to monotone lower bounds (§3.3)
  without implying anything for general circuits.

### Track C: information and communication, done where it provably works

- **C1 (M). Formulas and formal complexity measures.** Add a `Formula` type (fan-out 1) and prove
  that formula size ≥ any formal complexity measure. Then prove **Khrapchenko**:
  $L(f)\ge |E|^2/(|A||B|)$ for the Hamming-neighbor edges between $A\subseteq f^{-1}(1)$ and
  $B\subseteq f^{-1}(0)$, with $L(\mathrm{XOR}_n)\ge n^2$. Check first whether `complexitylib`
  already has a sorry-free version we can cite or bridge to rather than duplicate. *Why:* it is
  the canonical "progress without reuse" theorem, and our circuit framework should visibly
  specialize to it.
- **C2 (M). KW theorem, size version.** Formula ↔ KW protocol tree with the same number of
  leaves. *Why:* it is the bridge between formulas and information or communication, needed for C3
  and C4.
- **C3 (L, research). Khrapchenko as information.** Derive Khrapchenko's bound from an
  information-cost argument on the uniform distribution over Khrapchenko's edge set, in the GMWW
  style, and formalize it. *Why:* it is an explicit, checkable instance of "information progress
  per protocol step", the formula analogue of the note's intuition. Paper-proof first. We have
  not yet found this exact derivation in print `[guess]`.
- **C4 (M–L, research). A fixed-distribution ceiling for circuits.** Conjecture `[guess]`: a
  progress measure for circuits that depends only on the joint distribution of
  $(Z_S, f(X))$ under a fixed input distribution, and is continuous in it, gives at most $O(n)$
  (or at most the size of parity). This would be an analogue of the GMWW $2\log n$ observation.
  First goal: find the right continuity notion and prove the statement for the uniform
  distribution and $n\le 4$ via B3. *Why:* a clean negative result that sharpens the note's
  intuition, and plausibly new.

### Track D: the gate-elimination frontier

- **D1 (S). MOD and threshold tables.** Finish the corollary table on the Stockmeyer branch
  against B4 and the 5-input data. Mark which certified 5-input lower bounds the $2n+k-3$ formula
  already explains and which it does not. *Why:* it measures exactly where our formalized
  technique stops matching the truth.
- **D2 (L). Demenkov–Kulikov $3n-o(n)$ for affine dispersers.** It is the simplest proof past
  $2.5n$ and fits A5's potential lemma. Needs affine substitutions, which `DC.replace` already
  supports in spirit. Statement parameterized by an abstract "affine disperser" hypothesis, with
  no explicit construction needed at first. *Why:* it would be the first explicit-function-class
  bound above $2.5n$ formalized in a reviewed project, and it sets up D3.
- **D3 (L, high value). Check Mishra–Santhanam $3.5n$.** Formalize the fair-semi-circuit model and
  the potential $W$, then machine-check the roughly ten-case analysis showing
  $\Delta W\le 14\Delta a$. Where cases are local configurations of bounded size, discharge them
  with our SAT + LRAT pipeline or `decide`. *Why:* it is a brand-new, AI-assisted, unreviewed
  result whose core is exactly a per-step progress bound. Independent verification is useful to
  the community and squarely on-theme.
- **D4 (M). A small ceiling theorem.** Formalize a simple version of the GHKK limit: for the
  potential family $\mu = \text{gates} - \alpha\cdot\text{vars}$ with one substitution per step,
  exhibit functions (or circuit families) where no step can eliminate more than $c$ gates. *Why:*
  it states the ceiling of Track A's tool inside Lean, next to the tool.

### Track E: meta-complexity and proof complexity with our certificates

- **E1 (S). Proof-size data for $\mathrm{tt}(f,s)$.** We already log LRAT sizes (for example, 2.8 GB
  for MAJ₅ at $s=7$). Tabulate proof size against $n$, $s$ and the gap $C(f)-s$, with and without
  symmetry breaking. *Why:* it gives empirical data on Razborov's candidate hard tautologies at the
  only sizes anyone can reach.
- **E2 (M). Refuters from our Lean proofs.** Following Carmosino–Dang–Jackman, extract from
  `stockmeyer` an executable function that maps a too-small circuit to an input where it fails.
  Our proof currently uses `Classical.choice`. Identify where, and replace it with decidable
  choices where possible. *Why:* it gives a constructive version of a formalized lower bound
  and tests the "measures are algorithms" theme (§3.1) in Lean.
- **E3 (M). Conditional MCSP as a meta-complexity object.** Using B1, state $R_f$-MCSP formally,
  note its relation to multi-output MCSP, and prove the easy reductions (MCSP ≤ conditional MCSP;
  conditional MCSP ∈ NP via our encoder). *Why:* it records precisely why the optimal progress
  measure is hard to compute, which is the formal core of §2.2.

---

## 6. Suggested order and first milestones

1. **Milestone 1 (about a week): A1–A4 and B1.** Framework, universality, trivial measures,
   no-go lemmas, conditional encoder. All small, all core Lean, and each one sharpens the note.
2. **Milestone 2: B2–B4 and D1.** Certified data: remaining-work profiles, 4-input table,
   falsification harness, Stockmeyer comparison. First board entries with `[computed]` and
   `[Lean]` tags.
3. **Milestone 3: A5 and C1–C2.** Unify gate elimination and formula measures under the framework.
4. **Then pick one of the larger bets.** D3 (verify the newest $3.5n$ result) has the best ratio
   of external usefulness to risk. C4 (fixed-distribution ceiling) is the most direct answer to
   the note's question. D2 is the safe stepping stone to D3.

Steps that need Sal's decision: anything that runs long SAT jobs (B2 for 5-input functions, B4 if
slow), and whether to coordinate C1 with `complexitylib` rather than duplicate it.

## 7. Open questions this roadmap generates (for the board)

1. `[guess]` In B2, is the set of optimal first gates for symmetric functions always among
   $\{x_i\oplus x_j, x_i\wedge x_j\text{-type}\}$, as gate elimination's normal form suggests?
2. `[guess]` Is there a determination-style measure (§2.3) that recovers Schnorr's $2n-3$
   without restrictions? In other words, can "free variables under restriction" be expressed as a
   property of the available set $S$ alone?
3. `[guess]` C4's conjecture: do continuous fixed-distribution measures stop at $O(n)$?
4. `[guess]` Does the GHKK ceiling apply to the Mishra–Santhanam reparameterization framework, and
   with what constant?
5. `[guess]` How does LRAT size for $\mathrm{tt}(f, C(f)-1)$ grow with $n$ for symmetric $f$? Is
   symmetric $f$ easier for resolution than random $f$ at equal circuit size?

## 8. What was checked for this document

- Read on `main` at `bf480f0`: `docs/information-and-sat.md`, `MESSAGE_BOARD.md`,
  `MetaComplexity/Circuit.lean`, `MCSP.lean` (statements), `results/SUMMARY.md`, `README.md`.
  Read on the branch at `564d2d9`: `docs/stockmeyer-plan.md` and the statement lines of the
  `Stockmeyer/` files. No Lean was rebuilt for this document.
- Literature: abstracts and, where marked "read", the relevant sections of the cited papers,
  fetched on 13 December 2026. Claims marked `[cited]` without "read" come from abstracts,
  secondary sources or memory of the standard literature (for example, the classical bounds in §3.2),
  and should be checked before they appear in a paper.
- No Codex roadmap file was opened.
