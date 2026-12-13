# How much work does it take to decode the SAT bit?

*Discussion note from Sal and Codex, 13 December 2026*

Follow-up · [Research roadmap, finite examples and Lean proof plans](decoder-roadmap.md)

Sal proposed thinking of a 3-CNF formula as a message encoding one bit, SAT or UNSAT. A solver decodes that bit. The question we settled on was **how many intermediate results must a decoder construct to make the answer explicit?**

## Reading a bit and computing a bit

Let $F$ be a randomly chosen formula and $Y$ its satisfiability bit. Compare two messages, $F$ and $(Y,F)$. The second lets a decoder read the answer immediately. Yet both contain exactly the same Shannon information about $Y$ because $F$ determines $Y$ completely.

$$
H(Y \mid F)=0, \qquad I(F;Y)=I((Y,F);Y)=H(Y)\leq 1.
$$

The work of computing $Y$ has moved to the sender. We can distinguish two costs by specifying what the decoder gets for free.

- **Query complexity** counts input positions examined. The decoder can choose its next query based on earlier answers and compute freely between queries. Reading all $N$ bits of the formula always suffices in this model.
- **Circuit size** counts operations used to construct results. In [our circuit model](../MetaComplexity/Circuit.lean) all input bits are available from the start. Each gate applies any Boolean function of two earlier values. Later gates may reuse its output as often as they like.

For a fixed circuit with input $X$ and gate outputs $Z_1,\ldots,Z_s$, we have $H(Z_1,\ldots,Z_s\mid X)=0$. Each gate makes a relationship between inputs available for later use. We count the gates even when several produce the same bit value on a particular input.

## An example with equal information and different costs

Consider parity and majority on three independent, uniformly random bits $a,b,c$. Both outputs are equally likely to be 0 or 1. Both functions require three queries in the worst case. Flipping any unread bit changes parity. For majority, if the first two bits disagree, the third decides.

| Measure | Parity | Majority |
|---|---:|---:|
| Input entropy | 3 bits | 3 bits |
| Output entropy | 1 bit | 1 bit |
| Worst-case queries required | 3 | 3 |
| Minimum intermediate gate outputs, excluding the answer | 1 | 3 |
| Minimum gates, including the output gate | 2 | 4 |

For parity, compute $p=a\oplus b$ and then $p\oplus c$. One gate cannot suffice because it can depend on at most two inputs.

For majority, compute $u=a\land b$, $v=a\lor b$, $w=c\land v$, and finally $u\lor w$. The theorem [`MetaComplexity.Examples.maj3_size`](../MetaComplexity/Examples.lean) proves that four gates suffice and three cannot. Its use of `native_decide` also places trust in the Lean compiler.

## Which function would we measure for 3-SAT?

Fix a conventional binary encoding. Define $\mathrm{SAT}_N(x)$ to be 1 exactly when the $N$ bits of $x$ encode a satisfiable 3-CNF formula. Invalid encodings map to 0. **The circuit inputs describe the formula itself.** A circuit that instead takes an assignment and evaluates a fixed formula solves the easier verification problem.

Write $C(\mathrm{SAT}_N)$ for the minimum gate count over all circuits correct on every $N$-bit input. This is the size measure in [the repository's MCSP predicate](../MetaComplexity/MCSP.lean), applied here to the SAT decision function. The candidate conjecture is

$$
\text{For every fixed } k,\qquad C(\mathrm{SAT}_N)\notin O(N^k).
$$

This would prove $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and hence $\mathrm{P}\ne\mathrm{NP}$. It asks for a stronger separation because each input length may have its own independently chosen circuit. Whether $\mathrm{P}\ne\mathrm{NP}$ implies this circuit lower bound is unknown.

For an **equivalent** formulation of $\mathrm{P}\ne\mathrm{NP}$, require one deterministic algorithm that, given $1^N$, generates the circuit for length $N$ in polynomial time. The claim is that no such generator exists for 3-SAT. A generator would let us build and evaluate the circuit efficiently. Conversely, a polynomial-time decider can be unrolled into such a circuit family. See [Cook on P versus NP](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) and [Lovett on uniform and nonuniform computation](https://cseweb.ucsd.edu/classes/fa21/cse200-a/notes/6-boolean%20circuits.pdf).

## The open question about reuse

Size counts all gates. Depth counts the longest chain of dependent gates. Reuse lets one computed relationship contribute to many later deductions. Counting possible truth assignments alone misses how much work a shared result can save.

**Can we measure progress toward decoding the SAT bit in a way that bounds what one more gate can accomplish, even when it can use any earlier result?** A useful measure would have to account for all the results available together. Establishing a large gap between the starting inputs and the explicit answer, with a bound on progress per gate, would yield a circuit lower bound. We have no such measure yet.
