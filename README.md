# A quarter-power bound for finite Pierce expansions

**Jason Davies** · [jason@jasondavies.com](mailto:jason@jasondavies.com) · 13 December 2026

[Paper](paper/paper.pdf) · [TeX](paper/paper.tex) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Mathematical audit](AUDIT.md) · [Literature](LITERATURE.md) · [Verification](VERIFICATION.md) · [Submission notes](SUBMISSION.md)

For integers $0<b<a$, start at $b_0=b$ and set $b_{i+1}=a\bmod b_i$ while $b_i>0$. The first zero has index $P(a,b)$. Thus $P(a,b)$ counts the positive terms, including the start. For example, $35$ as dividend gives $22,13,9,8,3,2,1,0$ and length seven.

## Results

All logs are natural. Set $L=\log\log a$. **Theorem 1.1** gives, uniformly in the starting value,

$$
P(a,b)\le a^{1/4}\exp\!\left(\frac{L^2}{2\log 2}+O(L\log L)\right).
$$

For real $1\le A\le a$, put $s=\log A/\log a$ and let $V(a,b,A)$ count visits to $[A,2A)$ before the first zero. **Theorem 1.2** gives

$$
V(a,b,A)\le a^{s(1-s)}\exp\!\left(\frac{L^2}{2\log(1/s)}+O_c(L\log L)\right)
$$

uniformly on $c\le s\le 1-c$ for each fixed $0<c<1/2$. The maximum of $s(1-s)$ occurs at $A=\sqrt a$. Each error term in the exponent denotes an upper allowance $C L\log L$ for all sufficiently large $a$. The constant and threshold are absolute in the first theorem and depend only on $c$ in the second. The estimates are asymptotic.

**Corollary 1.3** covers all dividends and all indicated real endpoints, for every $\varepsilon>0$.

$$
 P(a,b)\ll_\varepsilon a^{1/4+\varepsilon},
 \qquad V(a,b,A)\ll_\varepsilon a^{s(1-s)+\varepsilon}.
$$

These bounds allow common factors and arbitrary patterns of quotient increments. The [earlier paper](https://hexagonmath.org/2610.00588v1) gave an unrestricted exponent $0.2941336553\ldots+\varepsilon$ and a separate quarter-power estimate depending on rises of the quotient increments. The present proof uses neither estimate. The factor above $a^{1/4}$ is subpolynomial. The [question of a uniform bound of order $(\log a)^2$](https://www.openproblemgarden.org/op/a_discrete_iteration_related_to_pierce_expansions) remains open.

## Reading the formal statements

[Challenge.lean](Challenge.lean) imports only Mathlib and defines `Run a b n x` in full. The sequence starts at $b$, is positive for $i<n$, follows the specified division rule up to $n$, and has $x_n=0$. All later values are unconstrained. The specification supplies six theorem types with deliberate proof holes for Comparator. [Solution.lean](Solution.lean) proves the same statements without importing the challenge. The names are in the namespace `PierceQuarter`.

| Compared theorem | Meaning |
| --- | --- |
| `exists_run` | Every pair of natural inputs has a finite run. A zero start has length zero. |
| `unique_run` | Runs from the same inputs have equal length and agree through the first zero. |
| `quarter_power` | The full estimate in Theorem 1.1, with a single constant and threshold for all starts. |
| `dyadic` | The full estimate in Theorem 1.2, with a single constant and threshold for each $c$. |
| `uniform` | The first bound of Corollary 1.3, with a constant depending only on $\varepsilon$. |
| `local_bound` | The second bound of Corollary 1.3, including $A=1$ and $A=a$. |

There are no unproved number-theoretic assumptions. The proof permits only `propext`, `Classical.choice` and `Quot.sound`. The development formally verifies the bounds and the finite-run conventions. The historical discussion and the introductory heuristic are expository.

## How the rank bound works

A narrow interval of remainders gives a matrix. Each row begins at one position of the orbit and follows several consecutive divisions. Its columns are monomials in the remainders and quotients. If $x,y$ are the current remainder and quotient, then $xy=a-x'$ with $x'$ the next remainder. This link makes it possible to charge a higher weight at each successive position.

1. [Order](PierceQuarter/Order.lean) and [Grades](PierceQuarter/Grades.lean) interleave the pure powers of the two variables by size. Centring a product makes it small. Its expansion can introduce terms beyond the chosen grade. [Transfer](PierceQuarter/Transfer.lean) and [Dual](PierceQuarter/Dual.lean) bound all moments of a linear combination of rows by induction on the length and the cost at the first position.
2. [Representatives](PierceQuarter/Representatives.lean) uses a normed quotient to obtain small columns modulo lower grades. [Minors](PierceQuarter/Minors.lean) shows that a nonzero integer minor of minimum total integer grade survives these corrections. The size bound holds on all rows even when the minor was chosen on a subset.
3. [Blocks](PierceQuarter/Blocks.lean) and [Tree](PierceQuarter/Tree.lean) use a power of a shifted first coordinate to separate groups of starts with small losses in rank. [Reduction](PierceQuarter/Reduction.lean) and [Counting](PierceQuarter/Counting.lean) bound the rank from above by counting pure powers. Their permitted degrees shrink geometrically, giving the leading coefficient in the logarithm.
4. [WindowBound](PierceQuarter/WindowBound.lean) bounds the number of starts. [Interval](PierceQuarter/Interval.lean) sums over short intervals and [Global](PierceQuarter/Global.lean) controls the variation of the logarithmic coefficient near $s=1/2$. [Estimates](PierceQuarter/Estimates.lean) and [Corollaries](PierceQuarter/Corollaries.lean) give the canonical forms of the four bounds.

The [audit](AUDIT.md) compares the two arguments in detail. The paper uses real logarithmic heights, orthogonal projection and a greedy basis. Lean uses rounded bit heights, separation in a normed quotient and minimisation of total grade. Intermediate constants differ. No difference in the claimed bounds or their ranges is known.

## Reproduction

The root is the Lean project. With Elan, Git and Python installed, run

```sh
python3 scripts/verify.py
```

The script fetches the required Mathlib cache, checks the pinned revisions, builds the proof with warnings treated as errors and reruns [the axiom audit](Axioms.lean). Use `--skip-cache` for prepared dependencies. See [VERIFICATION.md](VERIFICATION.md) for prerequisites, checker results and limitations.

| Command | Purpose |
| --- | --- |
| `make paper` | Build and inspect the self-contained pdfLaTeX manuscript. |
| `make audit` | Check sources, statements, metadata and exact finite examples. |
| `make controls` | Test rejection of an extra axiom, a changed coefficient and an inclusive upper endpoint. |
| `make compare` | Compare the six proved results to the independent specification with `lake comparator --paranoid`. |
| `make replay` | Export the theorem dependencies and run the six checker commands separately. |
| `make package` | Prepare and test the TeX ZIP and full source snapshot under `dist/`. |
| `make verify` | Run the packaging checks, build, replay, Comparator and negative controls. |

## Provenance and review

Jason Davies initiated and directed this investigation. GPT-6.3-Astra (OpenAI) developed the quarter-power arguments, worked out the Lean proofs, drafted the manuscript and supporting documents, and performed mathematical and bibliographic checks. The result grew out of working drafts from the same investigation. The preliminary publication package used a weaker error term. Its audit and its proof by residue classes apply to that earlier version.

The [elementary orbit file](PierceQuarter/Orbit.lean) adapts [the definitions from the earlier registered development](https://github.com/jasondavies/pierce-length-bound/blob/6da6511cea9f8526054dd5ad60d77164f45de52e/PierceLengthBound/Defs.lean) by changing imports and namespace. The verification tools also reuse prior work. No file or build product from the original checkout is needed. The [literature review](LITERATURE.md) documents the comparison with available results. Priority is uncertain. No independent human review of the present version is recorded.

The repository uses the [Apache License 2.0](LICENSE). The [metadata](formalization.yaml) and [Comparator configuration](comparator.json) are prepared for a separate Palomar record. This snapshot is for review and makes no claim of registration or publication.
