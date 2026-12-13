# Small tests of the decoding idea

[Roadmap](decoder-roadmap.md) · [Dense SAT](decoder-dense-sat.md) · [Prior art](decoder-reading.md)

**Evidence key.** `[computed]` means a reproducible finite calculation. `[paper]` marks a mathematical argument proposed for Lean. `[Lean]` identifies an existing repository theorem. The probes use no external solver. Neither probe is a verified decision procedure.

## Majority

### How far does the next gate get us?

`[computed]` Run [`python3 -B scripts/decoder_probe.py`](../scripts/decoder_probe.py). Row $t$ gives input $x_j$ the value of bit $j$ of $t$. A string lists row 0 first. Error counts below use each of the eight rows once.

| Target | Query errors at depths 0, 1, 2, 3 | Circuit errors at budgets 0, 1, 2, 3 | Exact circuit size |
|---|---|---|---|
| Parity `01101001` | 4, 4, 4, 0 | 4, 4, 0, 0 | 2 |
| Majority `00010111` | 4, 2, 2, 0 | 2, 2, 1, 1 | 4 |

A zero-query tree outputs a constant. A zero-gate circuit can return an input. This explains the first-column discrepancy. The probe branches adaptively in the tree model. In the circuit model it enumerates sets of available truth tables, retaining all earlier columns and using all 16 binary operations. The numbers of distinct *output tables* at budgets 0 through 3 are 3, 38, 152 and 232. It is essential to track which columns can coexist. Taking arbitrary pairs from a union of outputs reached by different circuits would give an unjustified discount.

`[Lean]` [`Examples.maj3_size`](../MetaComplexity/Examples.lean) establishes exact size four with `native_decide`. The three-input parity upper bound is two XORs, and a single gate misses a variable. The Lean parity result in that file is for **four** inputs.

### Why the entire weighted error curve agrees at two and three gates

`[paper, with two computed exclusions]` Write $w_i$ for the multiplicity of row $i$. For $s=2,3$, the proposed exact result is

$$
E_s(\mathrm{MAJ}_3,w)=\min(w_1,w_2,w_3,w_4,w_5,w_6,w_0+w_7).
$$

**Upper bound.** Each of the seven terms is attainable by a two-gate circuit.

- $a\lor(b\land c)$ misses only the row where $a$ alone is true. Permute the inputs to obtain each weight-one row.
- $a\land(b\lor c)$ misses only the row where $a$ alone is false. Permute again for the three weight-two rows.
- $\neg((a\oplus b)\oplus c)$ misses exactly the two constant rows. The second gate is XNOR.

**Lower bound.** A rival missing no mixed row either misses both extremes, is exact, or misses just one extreme. The last two cases would give a three-gate circuit for one of the three tables below.

| Row flipped relative to majority | Table | Status |
|---|---|---|
| None | `00010111` | `[Lean]` excluded by `maj3_not_three` |
| 0 | `10010111` | `[computed]` absent at budget 3 |
| 7 | `00010110` | `[computed]` absent at budget 3 |

To close the two gaps, the Lean project can reuse the [certificate script](../scripts/certify.sh) at size 3 on each missing table and embed the proofs, or prove that complementing the output and every input relates the last two. When using the symmetry, handle free projections separately. Keep the exact SAT encoding and proof flags matched. The counts above come from exhaustive enumeration.

Three consequences are immediate once those exclusions are certified.

1. A row set defeats every budgeted rival exactly when it contains all six mixed rows and at least one extreme. The two minimum sets are the cube minus row 0 and the cube minus row 7.
2. The seven error sets partition the cube. For any positive total mass $W$, some rival has error at most $W/7$. Unit mass on either minimum set attains this bound. More generally, equality holds precisely when the seven displayed terms are equal. This gives an elementary finite minimax proof without real analysis.
3. On uniform inputs, moving from one gate to two improves the best prediction. The third makes no improvement under **any** reweighting, even though achieving zero uniform error requires a fourth. A flat accuracy curve gives no reason to discard an intermediate computation.

### A small general theorem to extract

`[paper]` For target $f$ let $\mathcal D_s$ be the family of sets of rows on which a budget-$s$ circuit disagrees with it. Retain only inclusion-minimal sets. Two finite, nonempty families give the same optimum for all nonnegative integer weights **if and only if** their minimal families coincide.

One direction follows from monotonicity of weight under inclusion. Conversely, to test whether a set $D$ contains any attainable error set, put weight 1 off $D$ and 0 on $D$. The optimum vanishes exactly when the answer is yes. These tests recover the upward closure and hence the minimal members. This proof uses only binary weights.

`[computed]` On all 256 three-input targets, count ties with strictly positive *uniform* error. The final column counts how many of those ties persist for every nonnegative weighting, using the equivalence above.

| Gate budgets | Uniform ties | Ties for every weighting |
|---|---:|---:|
| 0 and 1 | 89 | 0 |
| 1 and 2 | 48 | 0 |
| 2 and 3 | 24 | 24 |

For example, target `10011000` has best uniform error one at both budgets 1 and 2. Keep only the rows marked 1 in `10011111`. Two gates now fit, one does not. Among the 24 final ties, 16 have seven singleton minimal errors and eight have six singletons plus a pair. A next test is to classify these under input permutations and sign changes. At budget zero, flipping an input is not a free operation in the local model.

## Query baseline

`[paper]` For a symmetric target given by bits $v_0,\ldots,v_n$ at successive Hamming weights, the least uniform error with at most $d\le n$ queries is

$$
 A_j=\sum_{r=0}^{n-d}\binom{n-d}{r}v_{j+r},\qquad
 Q_d=\sum_{j=0}^d\binom dj\min(A_j,2^{n-d}-A_j).
$$

Remove repeated queries and extend early leaves to depth $d$ by querying unused positions. Every transcript with $j$ ones has exactly $A_j$ positive completions. Its best constant prediction incurs the smaller class count. There are $\binom dj$ such transcripts, even when positions are chosen adaptively. Querying the same $d$ positions on all paths attains the bound. The displayed counts use uniform weights. For exchangeable weights each completion contributes the weight of its layer to the corresponding class, and adaptivity still gives no advantage. Expected query cost with exact answers is a separate problem.

An extension for arbitrary weights is to average a distribution over permutations when *maximizing* the minimum error on a symmetric target. Permuting input indices preserves the gate budget. Summing all permuted integer weight vectors multiplies both the total mass and any guaranteed lower bound by the group size. This allows a search over layer weights. It gives no license to restrict rival circuits to symmetric functions or to expect a minimum-support witness to remain small.

## An invisible step toward parity

`[paper, checked on three inputs]` The majority example compares *optimal circuits at different budgets*. Sal’s question also has a local version. Can we tell how much work remains in a computation if we know how well its best available wire predicts the answer under **every** distribution?

Let $p=a\oplus b\oplus c$ be the desired answer. Suppose we already have the three inputs and the following four wires, perhaps because another output required them.

$$
d=a\lor c,\quad e=\neg a\land c,\quad u=b\oplus d,\quad v=b\oplus e.
$$

Call this state $A$. Add the single wire $z=a\oplus b$ to obtain $B$. Here is what changes.

| Measurement | $A$ | $B$ |
|---|---|---|
| Least error of any available wire, for arbitrary weights $w$ | $E_0(A,p,w)$ | Same |
| Least error allowing the observer free negations and constants | $E_0^{\pm}(A,p,w)$ | Same |
| Fewest extra gates to get parity exactly | 2 | 1 |

**Why the wire is invisible to accuracy.** The error set of $z$ is the entire half $c=1$. The old wire $u$ errs only when $a=c=1$. Even if we can use $\neg z$, its errors are exactly the half $c=0$, and $v$ errs only where $a=1,c=0$. Thus each new option is dominated by an old one for every nonnegative weighting.

**Why it is progress.** In $B$, one XOR with $c$ finishes. In $A$, divide the wires into those independent of $b$ and those that flip with $b$. The former are $a,c,d,e$. The latter have form $b\oplus s$ with $s$ one of $0,d,e$.

- Two independent wires cannot recover $b$. Two flipping wires can only produce parity if their combining gate flips when both inputs flip. On the attained input pairs this makes the result a possibly negated projection. Indeed, the complementary pairs 00/11 and 01/10 each allow two choices of output orientation, and the four joint choices give the two projections and their negations. No existing signed wire is parity.
- With one wire of each kind, write the independent one as $t$. To recover $p$, the correction $(a\oplus c)\oplus s$ must be a function of $t$ alone, since $b\oplus s$ can take either value with $a,c$ fixed. The possible corrections are $a\oplus c$, $a\land c$ and $a\land\neg c$. None is constant or equal to $a,c,d,e$ or their complements, as a four-row check shows.

This proves the two-gate lower bound. The [probe](../scripts/decoder_probe.py) also tests every pair and gate directly. In Lean, prove the two pointwise error inclusions, apply monotonicity of weighted error, and use a finite check on the old pairs to finish. A proof that uses only an optimal error score as its state cannot distinguish these situations.

**Limit.** The old four wires need not occur in a shortest circuit for parity alone. Can we make the same argument along a shortest computation? With the repository’s ordinary output convention there is a particularly small example.

### A hidden step in a shortest circuit

Let $f$ accept just 110 and 001, in $(a,b,c)$ order. Compute $u=b\oplus c$, then $z=a\oplus b$, then $f=u\land\neg z$. The last expression is one binary gate. Before the second gate, $u$ errs only at 010 and 101. The new wire $z$ errs on both of those inputs and four more. Once again no weighting can reward the new wire as a direct predictor.

**Optimality.** Every input is essential. A two-gate circuit would first combine two inputs into a single bit and then read that bit and the third input. Fixing the pair could leave at most two distinct functions of the last input. In fact, each pair leaves three. The two accepted rows give opposite projections of the last bit, and both other settings give constant zero. This is the same obstruction used in the [dense SAT plan](decoder-dense-sat.md).

Here a free complement of $z$ *can* improve prediction under some weightings. The two examples isolate different issues. Can we combine optimality and invisibility even to signed observers?

`[computed]` The [probe](../scripts/decoder_probe.py) finds that **156 of the 256 three-input functions** have at least one shortest computation with a nonfinal step invisible under every weighting to an ordinary observer. **Zero** have such a step for an observer allowed free complements and constants. Both observers watch the *same* circuits with the repository’s original gate costs. Changing the observer does not change the synthesis problem.

| Exact gate count | Targets | With such a step, ordinary | With such a step, signed |
|---|---:|---:|---:|
| 0 or 1 | 38 | 0 | 0 |
| 2 | 114 | 52 | 0 |
| 3 | 80 | 80 | 0 |
| 4 | 24 | 24 | 0 |

The first row is automatic since there is no nonfinal gate. The last two rows are a warning about interpreting a wire’s polarity. Flipping its output and adjusting every reader can preserve the final computation while changing the value seen by an observer.

To reproduce the census, group prefixes by the set of columns available. A shortest computation cannot repeat a column because all readers could use the earlier one. For each state with $s=1,2,3$ extra columns, find all targets it can finish in one gate whose exact cost is $s+1$. The script checks that the last layer covers every remaining function. Propagate targets backward across legal one-gate extensions. An edge on a shortest path is invisible precisely when it preserves the minimal error family for the target. Count targets once, even when there are many paths.

**A small structural lemma to try first.** With signed observation let $H,K$ be old options, possibly signed or constant. A step adding $z$ is invisible for all weights iff there exist $H,K$ satisfying both pointwise implications

$$
 H=K\ \Longrightarrow\ f=H,\qquad H\ne K\ \Longrightarrow\ z=H.
$$

Indeed, the minimal-error characterization requires one old option $H$ whose errors are contained in those of $z$ and one $K$ whose errors are contained in those of $\neg z$. These two inclusions reduce to the implications by a Boolean case split. For the converse, the same case split establishes both inclusions. This gives a local pruning rule for a four-input search. Start with a bounded size and certify the optimum of any proposed witness separately. A negative result at one size leaves larger sizes open.

## Joint cost

### Why diminishing returns fails

`[paper, checked on three inputs]` Let $J(T)$ be the minimum total gate count of a single DAG containing all columns in $T$. Put $p=a\oplus b\oplus c$, $u=a\oplus b$, $v=a\oplus c$. Then

$$
J(\{p\})=J(\{p,u\})=J(\{p,v\})=2,\qquad J(\{p,u,v\})=3.
$$

Parity needs all three inputs. Either $u$ or $v$ can serve as the first gate in an optimal circuit for $p$. All three requested functions are distinct nonprojections, so three outputs require three gates and one extra XOR attains the bound. Submodularity on the sets $\{p,u\}$ and $\{p,v\}$ would give $2+2\ge3+2$.

### How large can the discrepancy get?

`[paper]` Let $p$ be parity on all $n\ge2$ inputs. For each nonempty subset $S$, let $p_S$ be its parity. Computing $p_S$ first and adding the remaining bits still costs $n-1$ gates. Support supplies the matching lower bound.

Suppose $M$ is a monotone, submodular lower bound on $J$ with $M(\{p\})=n-1$. Every $p_S$ has zero marginal value once $p$ is present. Diminishing returns and monotonicity keep that marginal at zero as more columns are added. Therefore, writing $T$ for all nonempty subset parities,

$$
 M(T)=n-1, \qquad J(T)=2^n-1-n.
$$

For the latter equality, every non-singleton needs its own gate. Build in order of subset size by removing one element and XORing its bit back in. For $n=2$ the two values agree. The asymptotic gap concerns a **joint** output problem and a bound tight on full parity. It does not rule out a strong measure for one target or a measure lacking submodularity. Razborov’s barrier uses a different domain and inequality.

### A positive test of sharing

`[paper]` For $k,r\ge1$, ask for the $r$ outputs $p\oplus y_i$ where $p=x_1\oplus\cdots\oplus x_k$ and all the $y_i$ are fresh. A shared circuit costs exactly $k+r-1$. Independent circuits cost $kr$. To see the shared lower bound, start with each input in a separate component. Each gate merges at most two components, keeping all syntactic dependencies of each wire together. Every output depends on all $x_j$ and its own $y_i$. The common $x_1$ forces all $k+r$ inputs into one component. An XOR chain followed by $r$ XORs matches the bound.

## Robust blocks

### A finite question from the literature

[Yianni and Allahyar, Definitions 5.6–5.7 and Section 9](https://arxiv.org/pdf/2611.30887) use blocks in a binary-identifier SAT encoding. Their condition S4 says that, for **each** input pair, fixing it in its four possible ways yields four different Boolean functions of the remaining inputs. A $k$-robust table passes S4 after any restriction leaving at least $k$ free positions. It suffices to test exactly $k$ because equal cofactors remain equal under common further restrictions retaining the pair.

The paper uses a margin of two free positions beyond $k$ in its composition argument. **How small can a full-degree block be if $3\le k\le r-2$ on $r$ input bits?** Full algebraic degree over $\mathbb F_2$ is equivalent to odd truth-table weight. Summing a multilinear polynomial over the cube cancels every monomial except the one containing all inputs.

### What the finite search gives

`[computed]` Run [`python3 -B scripts/robust_blocks.py`](../scripts/robust_blocks.py). Counts include every labelled truth table, with no quotient by symmetries.

| Inputs $r$ | Required free bits $k$ | Passing tables | Passing with odd weight |
|---|---|---:|---:|
| 3 | 3 | 0 | 0 |
| 4 | 4 | 9,816 | 4,224 |
| 5 | 4 | 109,728 | 53,760 |
| 6 | 4 | 0 | 0 |
| 7 | 5 | At least one | Witness below |

This 128-bit table has weight 65. Concatenate the two lines, starting at row 0. Local search found it. The script directly verifies all $\binom75 2^2=84$ five-faces, each with ten pairs and six comparisons per pair.

```text
1111011101000010000110100001001110010110110111011100000100100101
0100110011101000111110100111100100011110111000110111000010101100
```

If the negative checks are certified, this gives **minimum length seven with the two-position margin**. The three-input exclusion rules out $k=3$ everywhere by restriction. The six-input exclusion rules out $k=4$ for $r\ge6$. Larger $k$ with the margin already requires $r\ge7$. This is a finite parameter result. It does not improve the paper’s asymptotic circuit bound.

**Three inputs by hand.** If S4 held, the four parallel edges in each direction would carry the four distinct words 00, 01, 10, 11. Consequently every coordinate slice would contain exactly two ones. The all-one edge in the $y$ direction and the all-one edge in the $z$ direction must lie in different $x$ slices, since together they use at least three vertices. The $y$ edge contributes one 1 to the slice $y=1$, and the $z$ edge contributes either zero or two. That contradicts the required count of two.

### How to audit the negative result

The script uses two decompositions that share the same four-face predicate. A defect in that predicate could affect both checks.

- **Halves.** Split on one variable. Both halves must pass every internal four-face. Every crossing four-face joins two corresponding three-faces. For each possible lower half, intersect bit sets of compatible upper halves. This accounts for every table exactly once.
- **Quarters.** Split on two variables into ordered quarters $x,y,z,w$. Each must be one of the 9,816 four-bit tables. Each of $(x,y),(x,z),(y,w),(z,w)$ must form a passing five-bit table. This leaves 3,081,792 ordered squares, including repeats. Equal quarters violate S4 for the splitting pair. Of 364,896 squares with distinct corners, none passes all 24 remaining faces with both splitting coordinates free.

**Lean route.** First prove that list-based face selection agrees with restriction by an assignment and that the pair test is sound and complete. Certify the seven-bit table by a closed Boolean computation. For the exclusion, compare two approaches.

1. Prove the halves recurrence, then check a partition of the four-bit tables in small batches. Keep table generation outside the kernel if a verified checker can certify completeness.
2. Encode one SAT variable per row of the six-bit table. For each of 60 four-faces, six coordinate pairs and six pairs of settings, require a disagreement on at least one of four residual rows. Share XOR indicators for unordered row pairs at distance one or two. There are 64 primary variables, 672 indicators, 2,160 width-four disjunctions and four defining ternary clauses per indicator before simplification. Prove at least that every robust block gives a satisfying assignment. Then a checked LRAT refutation rules out every block. The existing MCSP-specific LRAT theorem cannot certify arbitrary CNF without a new semantic bridge. Test a satisfiable four- or five-bit case first to catch overconstraint.

If plain SAT is too expensive, branch on the first four-face and prove coverage of the cases. An unverified list of representatives cannot establish completeness. A smaller follow-up is to minimize the number of failed four-faces on six inputs, producing both a near miss and an obstruction to repairing it.
