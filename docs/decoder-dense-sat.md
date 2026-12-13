# A SAT family where every input bit has a meaning

[Roadmap C2](decoder-roadmap.md#c2-test-a-different-explicit-formula-representation) · [Finite checks](../scripts/decoder_probe.py) · [Prior art](decoder-reading.md)

**Status — proposed paper argument, pending Lean and independent review.** The aim is to test how much information survives deletion and how sharing affects the cost of exposing the SAT bit. This note gives a candidate linear bound for a specific dense encoding. No literature priority, asymptotic advance over other encodings or complexity-class separation is claimed.

## A concrete representation

Use $v\ge3$ propositional variables. For each unordered triple of distinct variables, take the eight choices of literal signs. Each signed clause has one switch, with 1 meaning present. There are

$$
 T=\binom v3, \qquad N=8T
$$

triples and switches respectively. Every mask of $N$ bits is legal. The function $F_v$ accepts exactly the satisfiable masks. Its inputs are switches, whereas the existentially quantified assignment has $v$ bits. For $v=3$ the function is NAND of the eight switches. The gate count is seven.

For induction, let $D$ be a set of permanently absent slots, $d=|D|$, and $F_{v,D}$ the decision function on the remaining switches. Write $e(f)$ for the number of essential inputs, those with some setting of the others on which a flip changes the output. Write $C(f)$ for minimum gate count in the repository’s full binary model. All lower bounds here allow arbitrary reuse.

### A first Lean example before the induction

Use $r\ge2$ variables $x_i$ and two additional variables $a,b$. Force $a$ false by including the four clauses $\neg a\lor (\pm x_1)\lor(\pm x_2)$ for all sign choices. Do the same for $b$. Include $\neg x_i\lor\neg x_j\lor a$ for every $i<j$. Leave only the $r$ clauses $x_i\lor a\lor b$ controlled by free switches, with every other slot absent.

The formula is satisfiable iff at most one switch is on. Two selected clauses would force two true variables. Conversely, the selected indices themselves give a satisfying assignment when there is at most one. At $r=3$ this realizes the complement of majority on three switches. The [probe](../scripts/decoder_probe.py) checked every mask at $r=3,4,5,6$. These small restrictions can catch a sign or indexing error before any lower-bound proof.

## How many switches can stay free?

**Short paper argument, independent of the gate bound.** What is the largest dimension of a flat on which SAT is constant? For this encoding the answer is the same for coordinate subcubes and arbitrary affine flats over $\mathbb F_2$.

| Constant value | Maximum dimension | Example attaining it |
|---|---|---|
| UNSAT | $N-8$ | Force all eight clauses of one triple present. |
| SAT | $N-T$ | Choose an assignment and force the $T$ clauses it falsifies absent. |

An UNSAT mask has weight at least eight because each signed triple excludes exactly one eighth of all assignments. A SAT mask has weight at most $N-T$ because any satisfying assignment falsifies one signed clause on each triple. These two inequalities already prove the upper bounds for coordinate subcubes by setting every free coordinate to zero or every free coordinate to one.

For a $q$-dimensional affine flat, select $q$ coordinates giving a bijective projection onto the $q$-cube. Pivot columns of a basis matrix work, and translating preserves bijectivity. The flat therefore contains a mask of weight at most $N-q$ and one of weight at least $q$. Apply the same inequalities. In Lean, separate the Boolean counting argument from the projection lemma so that only the latter needs linear algebra.

This is a concrete obstruction to [applying the affine-disperser bound](decoder-reading.md#4-sat-strong-two-dependence-and-explicit-limits). The equality cases suggest a sharper small theorem.

### Candidate rigidity lemma

**Claim.** Every maximum-dimensional monochromatic affine flat for a specified color fixes a set of coordinates, except possibly for SAT at $v=3$. In the UNSAT case the eight fixed clauses may come from different triples, but their falsifying subcubes must partition the assignment cube.

Use the bijective projection above. Each remaining coordinate is an affine function of the free ones. To show it is constant, it suffices to compare a single base point with its neighbors obtained by toggling each free bit in turn. The differences are the coefficients.

- **UNSAT.** With all free bits zero, all eight other bits must be one. At a neighbor, at most one of those can turn off. If one did, the two UNSAT masks would have weight eight and share seven clauses. In each mask the eight falsifying subcubes cover the cube without overlap, by equality in the counting bound. The two unshared clauses must therefore exclude the same remaining set. A signed clause is determined by that set because it specifies precisely the three fixed coordinates and their forbidden values. This contradicts the exchange of distinct slots.
- **SAT.** With all free bits one, all $T$ remaining bits must be zero. At a neighbor at most one can turn on. If one did, both masks would have weight $N-T$, so each set of absent switches would consist of all clauses falsified by some assignment. These two sets would differ by a single replacement. Distinct assignments disagree on an index and hence on the forbidden pattern of each of the $\binom{v-1}2$ triples through that index. For $v\ge4$ a single replacement is impossible.
- **Boundary.** At $v=3$ the hyperplane $x_1\oplus x_2\oplus x_3=0$ on three of the eight switches excludes the only UNSAT mask. It is a maximum SAT flat and fixes no switch.

For Lean, start with the two exchange impossibility lemmas. They are combinatorial and independent of the affine formalism. One follow-up is to classify the possible partitions into eight forbidden patterns. Another is to ask how many affine coefficients can survive a one-dimension loss. The above proof uses equality twice, so it gives no immediate stability guarantee.

## Candidate bound

For $d\le T-1$ the induction target is

$$
 C(F_{v,D}) \ \ge\ e(F_{v,D})-1+(T-1-d).
$$

At $D=\varnothing$ every switch is essential. Turn on the other seven signs on its triple and no others. The target then gives

$$
 C(F_v)\ge N+\binom v3-2=\tfrac98 N-2.
$$

For $v=4$ this predicts at least 34 gates for a 32-bit function, compared with 31 from support. The finite probe checks the combinatorial premise of the argument. It does **not** search for the minimum circuit on 32 input bits.

### 1. Count removed gates in a shared circuit

The starting point is the wire count in [Yianni and Allahyar, Lemmas 4.4–4.6](https://arxiv.org/pdf/2611.30887#page=5). We need a version that allows a restriction $f\to g$ to leave some surviving switches irrelevant. Regard $g$ temporarily as a function of the original inputs. Its essential set is contained in that of $f$. Assume $e(g)\ge2$.

Fix all additional inputs outside the support of $g$ to zero, preserving the already specified values. These extra settings leave $g$ unchanged. In a minimum circuit trimmed to the output, let $p$ be the number of input ports of gates that read fixed input variables. Two ports of a gate count twice. Each lost essential input was used at least once. Thus $p\ge e(f)-e(g)$, with a further unit if a lost essential input had two uses.

Mark the fixed sources. In gate order, mark a gate when both its incoming ports are marked. Let $h$ be the number of marked gates and $b$ the number with exactly one marked port. The number of marked incoming ports is $2h+b$. All $h$ marked gates have a reader since the output remains nonconstant. Hence $2h+b\ge p+h$.

Each of the $h+b$ gates can be removed. A gate with one fixed argument is a unary function, so represent it by a constant or a signed wire and absorb signs into the truth tables of consumers. Process each surviving gate once regardless of fan-out. If the final wire is negated, complement its producing gate. The assumption $e(g)\ge2$ excludes an output that would require negating a bare input. This gives

$$
 C(f)\ge C(g)+e(f)-e(g)+\delta,
$$

where $\delta=1$ if a lost essential input was used twice, and 0 otherwise. The calculation never sums costs of independently optimized subcircuits.

### 2. Isolate an assignment when few incident clauses are missing

Let $c=\binom{v-1}2$, and let $L_i$ count deleted **signed slots** whose triple contains propositional variable $i$. Suppose every $L_i\le c-1$. For any assignment $a$, turn on every remaining clause satisfied by $a$ and turn off the rest. Only $a$ satisfies this mask.

Indeed, take a different assignment $b$ and an index $i$ where it differs. For each of the $c$ triples through $i$ there is one clause falsified by $b$. All these clauses are satisfied by $a$. At least one survives. This also proves every remaining switch essential by starting from an assignment falsifying its clause and then activating the clause.

For two distinct remaining clauses $X,Y$, let $h_{ij}$ be the residual SAT function with their switches set to $i,j$. The following step needs only **three** distinct residuals. Let $v\ge4$.

- Choose $a$ falsifying $X$ and satisfying $Y$. Such an assignment exists because the two falsifying subcubes are different and have equal size. Set all other switches according to $a$ as above. Then $h_{01}=1$ and $h_{11}=0$ on this context. Swap the roles to separate $h_{10}$ from $h_{11}$.
- Suppose $h_{10}=h_{01}$ as functions. In the first context, there is a satisfying assignment $b$ after replacing $Y$ with $X$. It differs from $a$ on some variable of $X$. For **every** changed variable $i$, all $c$ clauses through $i$ falsified by $b$ are true at $a$. The only one that can be absent apart from the deletions is $Y$. Thus $b$ falsifies $Y$, $i$ belongs to $Y$, and all $c-1$ deleted clauses through $i$ are false at $b$.
- A changed variable in $X$ must therefore occur with opposite signs in $X$ and $Y$. Fix such an index $i$. Repeat the argument with $X,Y$ swapped. That same $i$ must change again, since the falsifying assignments for $X$ and $Y$ give it opposite values. Now the same $c-1>0$ deleted clauses through $i$ would have to be false at the opposite value of $i$. Their fixed sign on $i$ makes this impossible.

Hence $h_{01},h_{10},h_{11}$ are distinct. With the stronger assumption $L_i\le c-2$, isolation survives omission of one further clause, giving four distinct residuals directly. This easier lemma is a good fallback.

**Finite check.** At $v=4$, low load implies $3d=\sum_i L_i\le4\cdot2$, hence $d\le2$. The probe considers zero, one or two deleted signed slots and every remaining unordered pair. In each of 231,136 cases it builds two assignment contexts and evaluates the four residuals on both. In 230,848 cases the resulting two-bit patterns separate four residuals, and in 288 they separate three. Three patterns on these tests do not imply that the full functions have only three different cofactors.

### 3. Use the extra reader

The first gate of a trimmed minimum circuit for a function with at least two essential inputs can be taken to read two distinct inputs. Eliminate constants, projections and negations as in step 1. If both inputs were read only by this gate, fixing the pair could leave at most two residual functions, determined by its single output bit. Step 2 therefore forces some input of that gate to be read again. Setting that input to zero removes at least one extra gate in step 1.

This is Schnorr’s familiar second-reader argument. [Claude’s Stockmeyer formalization](../MetaComplexity/Stockmeyer/Base.lean) has a version for symmetric functions. Here the hypothesis concerns pairs of **clause switches**.

### 4. Induct without charging a deletion twice

Use lexicographic induction on $(v,T-1-d)$. At every state with $d<T$, the all-present mask is UNSAT because any assignment falsifies one slot per triple and fewer than $T$ were deleted. The empty mask and every singleton mask are SAT. Hence the function has at least two essential coordinates. Otherwise it would be constant or determined by a single switch, contradicting those values.

- **Base.** If $d=T-1$, the usual fan-in bound $C(f)\ge e(f)-1$ suffices. This includes $v=3$.
- **High load.** If some $L_i\ge c$, set every surviving slot through $i$ to zero. The smaller function is the same problem on $v-1$ propositional variables, up to unused slots and renaming. Now $T'=T-c$ and $d'=d-L_i$. Consequently $T'-1-d'\ge T-1-d$. Apply step 1 with $\delta=0$, then the inductive bound. The support terms telescope. There is no need to assume every switch remains essential in the smaller function.
- **Low load.** Otherwise apply steps 2 and 3, removing one twice-read input by setting its switch to zero. Now $d'=d+1$, so the second induction parameter decreases by one. Step 1 supplies exactly the extra unit needed. If additional switches become inessential, they are counted through the support difference. They are not added to $D$ in the induction parameter.

For the high-load step $v>3$ because the base case has already returned. In both steps the new $d'$ is strictly less than $T'$. This is where the final-output caveat in step 1 is discharged.

## Lean work packages and falsification tests

| Order | Suggested statement | Check before proceeding |
|---|---|---|
| D1 | `dense_sat_iff` on triples $i<j<k$ with forbidden three-bit patterns, then `dense3_eq_nand` | Show exact correspondence with [`CNF.Holds`](../MetaComplexity/CNF.lean), including polarity. |
| D2 | `dense_threshold_slice`, `full_mask_unsat`, `two_essential` | Check both directions and the boundary $d=T$. Deleting all clauses falsified by one assignment makes the all-present residual SAT. |
| D3 | `isolates_of_low_load` and `three_residuals_of_low_load` | Prove the easier $c-2$ version first. Exercise the two-sign contradiction on overlapping and disjoint triples. |
| D4 | `restrict_with_lost_support` and `extra_port` for general circuits | First prove the port identity on live gates. Then separately compile constants and signed references. Test repeated ports, dead gates and one-essential outputs. |
| D5 | `dense_drop_var` and the lexicographic induction | Prove that dropping an index reorders the remaining slots bijectively. Carry unused coordinates explicitly until the support comparison. |

A useful failure is a counterexample to D3 or D4 with all hypotheses recorded. Keep the weaker isolation and query lemmas if either fails. Even a completed D5 would establish a **linear** bound in the length of this mask encoding. The binary identifier format in the cited preprint has a different length, different illegal strings and different restrictions.
