# Literature review for the quarter-power bound

This updates the literature review of 12 December 2026 with a further search on 13 December. Here $a$ is the fixed dividend, $b$ is the initial remainder and $M(a)=\max_{0<b<a}P(a,b)$. Many sources write the numerator first. When their maximum includes $b=a$, the extra expansion has length one and does not change $M(a)$ for $a\ge2$.

## Comparison with earlier results

The principal comparison is with [Davies, Theorem 1.1](https://hexagonmath.org/pdf/2610.00588v1#page=2). Its unrestricted upper exponent, before the arbitrary $\varepsilon$, is $(41301-3\sqrt{82849})/137480=0.2941336553\ldots$. [Theorem 1.1](paper/paper.pdf#page=1) gives $1/4$ with the factor $\exp(L^2/(2\log 2)+O(L\log L))$, where $L=\log\log a$. The older [Theorem 1.5](https://hexagonmath.org/pdf/2610.00588v1#page=5) already has a quarter power multiplied by $\sqrt{1+r}$, where $r$ counts rises of the quotient increments. That result can be sharper on special orbits. The new estimate is uniform in $r$. Its proof does not import the earlier results on Hankel determinants, integer points on curves or Hilbert irreducibility.

The conjectural uniform $O((\log a)^2)$ bound appears on [page 44 of Erdős and Shallit](https://www.numdam.org/item/JTNB_1991__3_1_43_0.pdf#page=3) and in [Shallit’s 2008 problem](https://www.openproblemgarden.org/op/a_discrete_iteration_related_to_pierce_expansions). The new theorem leaves this question open. It supplies an upper estimate only. The actual maximum may grow much more slowly.

| Primary source | Where to look and what it establishes |
| --- | --- |
| [T. A. Pierce, 1929](https://www.jstor.org/stable/2299963) | The original algorithm, *American Mathematical Monthly* **36**, 523–525. The manuscript derives the finite expansion directly. |
| [J. O. Shallit, 1986](https://www.fq.math.ca/Scanned/24-1/shallit.pdf#page=17) | Theorem 19 gives $M(a)<2\sqrt a$. On the same page Shallit suggests $O(\log a)$ and states a lower bound of order $\log a/\log\log a$ for infinitely many $a$ in Theorem 20. The metric theorems earlier in the paper concern a different regime. |
| [M. E. Mays, 1987](https://www.fq.math.ca/Scanned/25-3/mays.pdf#page=6) | Algorithm 6, pp. 209–210, is the fixed-dividend process. Table 1 gives small examples, including the pair $(35,22)$. |
| [P. Erdős and J. O. Shallit, 1991](https://www.numdam.org/item/JTNB_1991__3_1_43_0/) | [Theorem 2, p. 46](https://www.numdam.org/item/JTNB_1991__3_1_43_0.pdf#page=5) gives $M(a)\ll_\varepsilon a^{1/3+\varepsilon}$ by counting divisors associated to a repeated drop. [Theorem 6, pp. 48–49](https://www.numdam.org/item/JTNB_1991__3_1_43_0.pdf#page=7) gives $M(a)>c\log a$ infinitely often. The reference uses the series name in the Numdam record. |
| [V. Kešelj, 1996](https://cs.uwaterloo.ca/research/tr/1996/21/cs-96-21.pdf#page=18) | Theorem 2, printed p. 15 of Waterloo report CS-96-21, gives $(\sqrt[3]{18}+o(1))a^{1/3}(\log a)^{1/3}$ as an upper bound. The logarithmic factor is visible in the original typeset statement. [Theorem 3, p. 18](https://cs.uwaterloo.ca/research/tr/1996/21/cs-96-21.pdf#page=21) gives $M(a)>(1-\varepsilon)\log a/\log\log a$ for every fixed $\varepsilon>0$ and all sufficiently large $a$. |
| [Z. Chase and M. Pandey, 2022](https://arxiv.org/abs/2211.08374) | [Theorems 1.1 and 1.2](https://arxiv.org/pdf/2211.08374#page=2) give $M(a)\ll_\varepsilon a^{1/3-2/177+\varepsilon}$ and $M(a)\gg\log a/\log\log a$ for all large $a$. Section 3 uses exponential sums in the upper bound. |
| [J. Davies, 2026](https://hexagonmath.org/2610.00588v1) | Version 1, 27 October. Theorems 1.1 and 1.5 are the two comparisons above. |

The difference between an infinite subsequence and all sufficiently large dividends matters for the lower bounds. [Ahn, p. 2](https://arxiv.org/pdf/2610.26594#page=2) credits Kešelj with the bound for all sufficiently large dividends. [Baraskar, Gokhale, Jain and Kieżun, Theorem 1.5](https://arxiv.org/pdf/2609.24412#page=5) also prove $M(a)\ge K(a)-1$ for all sufficiently large $a$, with $K(a)$ the largest $k$ for which $k!<a$.

[Open Problem Garden](https://www.openproblemgarden.org/op/a_discrete_iteration_related_to_pierce_expansions) and [the 2014 MathOverflow question](https://mathoverflow.net/questions/164129/improving-known-bounds-for-pierce-expansions-cash-prize) use a bare cube root in their background summaries. The article attributes each earlier exponent to its primary statement with its own loss. [Shallit’s talk notes](https://cs.uwaterloo.ca/~shallit/talks.html) mention an unpublished $3/10$ bound under Open Problem 19. No proof is linked there for that claim. The comparison uses the accessible theorems.

## Questions with different quantifiers

* [Ahn, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2610.26594#page=3) concern the mean over numerators of a given denominator and the proportion having a short expansion. In particular the mean divided by $\sqrt{\log a}$ has lower limit at least $\sqrt2$. This gives useful information about typical starting values. The paper here needs upper bounds uniform over *every* starting value.
* [Baraskar and Vukusic, 2026](https://cs.uwaterloo.ca/journals/JIS/VOL29/Vukusic/vukusic2.pdf) count distinct remainders as the starting value varies. [Baraskar, Gokhale, Jain and Kieżun, 2026](https://arxiv.org/abs/2609.24412) prove nonconvergence of the normalised sizes of iterated remainder sets at each fixed depth at least two. The local estimate in the manuscript fixes one starting value, ranges over all depths, and counts visits in a prescribed size interval.

## Method and the local result

[Theorem 1.2](paper/paper.pdf#page=2) bounds the visits to $[a^s,2a^s)$ with power $s(1-s)$ and logarithmic coefficient $1/(2\log(1/s))$ uniformly on compact interior ranges. All divisions in one row belong to a single orbit. The argument uses the exact links between consecutive positions to bound the length uniformly in the initial value.

The comparison between a real size estimate and a nonzero integer determinant is familiar from [Bombieri and Pila](https://doi.org/10.1215/S0012-7094-89-05915-2), especially [pp. 5–6 of the authors’ copy](https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=5). Here the small columns come from bounding linear functionals on the evaluation space. A separating polynomial then gives a lower bound for the rank on a union of groups. The paper proves these steps directly. The residue classes and singular equations in a preparatory proof are no longer used.

## Search scope and limitations

The preparatory review checked the older typeset scans where text extraction lost mathematical symbols. The update revisited the primary statements, the comparison with the earlier Davies paper, and the distinction between visits on one orbit and results about typical starts or fixed depths. The searches covered the Waterloo reports and problem pages, bibliographies, arXiv, Hexagon and web results for *finite Pierce series*, *Pierce expansions*, *iterating the division algorithm*, *iterated remainders*, *longest Pierce remainder chain* and $x\mapsto n\bmod x$, including combinations with *quarter power*, *1/4*, *3/10*, *upper bound* and author names.

No equally strong unrestricted upper estimate was located among the works reviewed. Searches can miss recent, unpublished or differently indexed work. The paper compares its results with named theorems and makes no priority claim.
