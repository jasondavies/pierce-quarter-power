# Mathematical audit and guide for independent review

This audit concerns the [paper](paper/paper.pdf), its [source](paper/paper.tex) and the six claims in [Challenge.lean](Challenge.lean). The two quantitative bounds, including the leading coefficients, are in [Solution.lean](Solution.lean). The [verification notes](VERIFICATION.md) cover the mechanical checks.

**Finding.** The review below found no unresolved mathematical step in the advertised bounds. It records a rederivation by the agent preparing this version. The earlier separate Codex audit applied to a weaker quantitative theorem proved by a different argument. Independent human review of the current paper remains outstanding. The most useful checks are the order of the two inductions in §4, the use of all rows in Lemma 5.1 and the two losses per split in Proposition 5.3.

## Scope and quantifiers

Write $N=\log a$ and $L=\log N$. The quantitative assertions are upper bounds for large $a$. In each one, replace $O(L\log L)$ by $C L\log L$ for some $C>0$ and take $a\ge a_0$. In Theorem 1.1 both constants are absolute. In Theorem 1.2 they can depend on $c$ alone. In particular, $s$ can move with $a$ arbitrarily in $[c,1-c]$. The corollary allows all $1\le A\le a$ and all $0<b<a$ with constants depending only on $\varepsilon$.

| Written claim | Compared declaration in `PierceQuarter` | Check |
| --- | --- | --- |
| §1, existence of the finite run | `exists_run` | The positive remainders strictly decrease. Lean also handles zero inputs. |
| §1, well-defined length | `unique_run` | Two given runs have the same length and agree at each index up to and including the first zero. |
| Theorem 1.1 | `quarter_power` | $a^{1/4}$ times an exponential with leading term $L^2/(2\log 2)$. |
| Theorem 1.2 | `dyadic` | $a^{s(1-s)}$ times an exponential with leading term $L^2/(2\log(1/s))$. |
| Corollary 1.3, first part | `uniform` | $C_\varepsilon a^{1/4+\varepsilon}$ for the whole run. |
| Corollary 1.3, second part | `local_bound` | $C_\varepsilon a^{s(1-s)+\varepsilon}$ for visits to a real half-open interval. |

The canonical orbit in [Orbit.lean](PierceQuarter/Orbit.lean) stays at zero once reached. The independent specification leaves the sequence arbitrary after its first zero. The indexing convention counts $b$ itself, excludes the final zero and gives length one when $b$ divides $a$. `agrees`, `length_eq` and `run_visits` prove the transfer. The last of these rewrites exactly the finite set in the public statement. For $b=0$ no positive term occurs. When $0<b<a$ we have $a\ge2$, so $s$ is well-defined in the corollary. Neither the canonical length nor the statement requires reducing the fraction.

## Checking the argument in real variables

### Separation of rows, Lemma 2.1

For $m\ge8$ the number $k=\lceil m/4\rceil$ is at least two, so the shortest interval has positive length $D$. No interval of length less than $D$ contains $k$ values. Three closed intervals of length $2D/3$ suffice to cover the interval of radius $D$, even if endpoints coincide. Hence fewer than $3m/4$ values lie within that radius. The inner part contains at least $k$ values, the outer part more than $m/4$. Discarding an annulus open on the left and closed on the right counts a boundary value at most once.

Since $R+h\le D$ and $h=D/(2J)$, the factor separating the two sets satisfies

$$
\frac T2\log(1+h/R)\ \ge\ \frac{Th}{2(R+h)}\ \ge\ \frac{T}{4J}.
$$

The weaker $E=T/(8J)$ in the paper suffices. Outer rows can be divided by $f$, including when $T$ is odd. On the selected rows the two diagonal blocks have determinants of absolute value at least one. Each off-diagonal entry is at most $e^{K-E}$ in absolute value **because the column bound holds on the whole sample**, even on the rows of the other group.

Let $d$ be the rank defect of the rescaled matrix of order $r$. Each term in the multilinear expansion using fewer than $d$ error columns has more than $r-d$ original columns and vanishes. Bounding the other terms entrywise gives $1\le 2^r r!e^{Kr-Ed}$. The inequality $r!\le m^r$ gives the claimed rank factor. Rescaling the rows preserves rank. Membership of the unscaled columns in the larger space is what bounds that rank from above.

### Positions, endpoints and weights, §3

A row has $n+1$ remainders and $n+1$ quotients. There are $n$ links between positions. The last quotient is $\lfloor a/x_n\rfloor$, even if the next remainder leaves the block or vanishes. The proof needs no link after the last position. The block minimum $B$ is common to all starts and stays fixed when one passes to a tail. We use $C=a/B$, so $BC=a$ exactly. The quotient error is at most $a^{-t}/64+1/C$ with

$$
1/C < 2a^{s-1}=2a^{-t-(1-s)^2}\le 2a^{-t-c^2}.
$$

This justifies (3.3) uniformly. The derivative of $p(1-p)$ has magnitude at most one on $[0,1]$. Thus $a^{|pq-t|}\le 2$, even when this factor is later raised to a large power.

The pure powers are indexed by signed exponents. The index of $x^u$ is $u+\lfloor pu/q\rfloor$. For $v>0$ the index of $y^v$ is $v+\lceil qv/p\rceil-1$. These two formulas settle ties and give consecutive signed exponents in every prefix. One endpoint is added at step $j>0$. Consequently one of $w_j/p=P_j$ and $w_j/q=Q_j$ holds and the other quotient is at most its endpoint plus one. Since $p+q=1$, this yields $w_j\le pq(j+1)$.

Multiplying by $x$ moves the signed exponent up by one. On the negative side the residual index decreases and $h$ increases by one. On the nonnegative side it increases by at most $1+\lceil p/q\rceil$ and $h$ stays fixed. Thus the cost in grade is at most $G=p+2\tau(1+\lceil p/q\rceil)$. Here $G-s=O_c(L^{-2})+O(1/N)\le 1/L$ eventually, giving $\lambda G\le1$. The proof needs this one multiplication estimate. A general subadditivity assertion for the grade is unnecessary.

### Induction on moments, Proposition 4.1 and Lemma 4.2

The outer induction removes the first position but keeps the original row index set. Repeated values in a tail cause no problem for a functional on these coordinates. Restarting the tail grades at position zero is essential. For a formal tail monomial $M$, multiplication by $x_1$ costs at most $G$ in that restarted grade. Apply the functional to $(a-x_1)M$ and divide by $a^{\lambda\sigma(M)}$. This proves (4.2) even if the product exceeds the cutoff, because the right side uses all tail moments.

For $E_j$, equation (3.4) gives $a^{w_j-tj}16^{-j}\le a^{pq}8^{-j}$. In the binomial expansion the term with signed exponent $u_j-v_j$ is unique. Reaching the positive endpoint requires $u=P_j,v=0$, and reaching the negative endpoint requires $u=0,v=Q_j$. At $j=0$ the product is one. The sign and the factor $a^{w_j}$ therefore give leading coefficient one.

For any remaining term, write $d=j-k$ and $h=\min(u,v)$. On the side $u\ge v$ we have $P_k=u-v$, including the constant case. Thus $(P_j-u)+v=P_j-P_k\le d$, so $h\le d$ and the binomial product is at most $(j+1)^d$. On the other side use $u+(Q_j-v)$. The factor $a^{-h}$ in the coefficient cancels the $a^h$ in $(2a)^h$. After division by $H_j$ the total error multiplier is at most

$$
(j+1)^2\max_{d\ge1}\big(2(j+1)e^{-2\tau N}\big)^d
\le 2(j+1)^3 e^{-2\tau N}\le e^{-\tau N}.
$$

Both inequalities hold for $j\le N^2$ once $a$ is sufficiently large, since $N/L^2\gg L$ with ratio tending to infinity. For $j>N^2$, the reserve $\tau j>F$ instead gives $2^j a^{w_j}\le a^{g_j-S}$ directly, without the binomial estimate.

For the outer base case, $\lambda\alpha\le1$ follows from $s\ge c$ and $\alpha=c/2$. In the induction step the inner hypothesis on $k<j$ controls the difference between the centred functional and the pure one on **all** tail monomials. The outer hypothesis is then applied to the centred functional, whose norm is at most $a\|\ell\|$. Write $b'=\max(0,S-g_j)/\lambda$. It is nonnegative and lies below both cutoff caps. There are two identities to check.

* If $b'>0$, $\lambda g_j+(\lambda^2-\lambda)b'=g_j+(\lambda-1)S$. This is the comparison of the two normalisations for low moments. If $b'=0$, the strict low set is empty.
* For every $j$, $-\lambda b'\le g_j-S$. Thus $a^{2n-\lambda b'}\le a^{-1}H_j a^{2n+1-\lambda S}$.

The low part and the functional-norm term together use at most half of $H_jD$. The relative error $(2^{n-1}+1)e^{-N/L^2}$ tends to zero uniformly for $n\le n_*=O_c(L)$. These estimates close the induction without presuming invertibility of an evaluation matrix. At full grade $R\ge S$, each additional factor $xy$ costs at most $2a\le a^{1+\tau}$ and $R+(\lambda-1)S\le\lambda R$. The case $R=S$ therefore belongs to the high part. This is exactly the case needed for the minor argument.

### From moments to rank, Lemmas 5.1 and 5.2

The projection is on the Euclidean space of **all** rows. Independence is selected on a specified subset. These operations have different roles. A strictly lower-grade column, restricted to the subset, belongs to the span of the earlier greedy choices there. Replacing each selected column by its residual therefore acts on the restricted minor by a triangular matrix with diagonal entries one. Equal-grade columns do not enter the projection. Only the determinant of the original minor needs to be integral.

The functional $f\mapsto\langle R,f\rangle$ has dual norm $\sum_i |R_i|$, bounded by $\sqrt a\|R\|_2$ because starts are distinct positive integers below $a$. It annihilates all strictly lower grades. Applying (4.1) at the grade of the selected monomial cancels the two powers $a^{\lambda S_0}$ and $a^{-\lambda S_0}$. This gives $\|R\|_\infty\le a^{2n+2}$, also when $R=0$. The same $K$ works for every subset.

The reduction for the dimension bound is a separate argument. Removing a pair and then inserting $x_{i+1}$ costs at most $-(1+\tau)\lambda^i+G\lambda^{i+1}<0$ in grade. Each new term has smaller total degree. A power at the last position cannot occur at this cutoff, since $\alpha\lambda^{n_*}>F$. Consequently the iteration terminates and only pure powers need counting. Minimality of $n_*$ gives $F\lambda^{-i}\ge\alpha$ at $i<n_*$. Hence the logarithmic sum is bounded above by

$$
n_*\log F-\binom{n_*}{2}\log\lambda+O_c(n_*)
  =\frac{(\log F)^2}{2\log\lambda}+O_c(\log F).
$$

The identity $\log F=L+7\log L$ gives the required error term. Treating the two powers at one position as independent throughout would lose the factor $1/2$.

### Iterating the split, Proposition 5.3

For a block of $r$ terms there are exactly $\max(0,r-n)$ starts. It is legitimate to sample some starts for the lower bound, since the rank of a restriction cannot exceed the full rank. The space and its grade are fixed before sampling. The two key inequalities, with $J=\lceil L\rceil$ and $T=\lceil NL^4\rceil$, are

$$
8J(K+\log(2m))/T=O_c(L^{-2})\le 1/L,\qquad
\lceil4\log m\rceil T = O(N L^{13/2})\le NL^7.
$$

Here $K=(2n+2)N$, $m\le a$, and $\log m\le L^{5/2}$. The binomial expansion of $(x_0-z_0)^T$ raises grade by at most $TG\le T$. Every descent has enough remaining grade. The depth bound follows from $4\log(4/3)>1$. A leaf of fewer than eight rows has rank at least its size divided by eight. At an internal node apply the rank inequality to the union of the two children and use monotonicity under adding back discarded rows. One factor $1-1/L$ pays for discarded rows and one for rank loss. Induction with the remaining depth gives $m(1-1/L)^{2h}/8$ at the root.

Taking logarithms costs $O((\log m)/L+1)$. Move the term involving $\log m$ to the left before estimating it. Division by $1-O(1/L)$ increases a main term of order $L^2$ by only $O_c(L)$. If the sample size were $\lfloor\exp(L^{5/2})\rfloor$, its logarithm would exceed the resulting $O_c(L^2)$ bound. Thus all starts were counted. This avoids using an unproved upper bound on tree depth for the original block.

### Uniformity and endpoint cases, §6

Dividing $[A,2A)$ into $\lceil64a^t\rceil$ equal cells gives the required relative width since $B\ge A$. Strict decrease prevents a return to a cell. Within a cell the possible loss of $n$ starts is additive per cell and is already included in Proposition 5.3. The local logarithmic coefficient changes by $O_c(1/L)$ when $\lambda=1/(s+1/L)$ is replaced by $1/s$. Both logarithms stay uniformly away from zero.

Distinct remainders bound the count by $2A$ and distinct positive quotients by $a/A$. On $[1/5,4/5]$, with $d=|s-1/2|$, the coefficient change is at most $H d$ for an absolute $H$. The largest possible value of $-Nd^2+HL^2d$ is $H^2L^4/(4N)$, which tends to zero. This step matters because the local coefficient alone is larger to the right of $1/2$. Summing at most $1+\lfloor\log_2 a\rfloor$ intervals costs $O(L)$ in the exponent.

For the local corollary, outside $[c,1-c]$ the elementary bound is at most $2a^c$ for $c=\min(1/5,\varepsilon/2)$. In the interior, the logarithmic terms are $o_\varepsilon(\log a)$ uniformly. The finite set of smaller dividends has a trivial uniform bound $P(a,b)\le b$, even though $A$ ranges over a continuum.

## Differences between the paper and Lean

The external claims coincide. Some intermediate statements in §§2–5 are specific to the presentation on paper. They have no literal Lean counterpart. Follow the links below to compare the arguments. To avoid a conflict of notation, this section calls the field `Gauge.N` by the letter $H$. The paper uses $N=\log a$.

### Scales and columns

1. [Size](PierceQuarter/Size.lean), [Heights](PierceQuarter/Heights.lean), [Stride](PierceQuarter/Stride.lean), [Scale](PierceQuarter/Scale.lean) and [Length](PierceQuarter/Length.lean) choose an integer $M\ge4$ with $2/M\le c$. Write $p_*=\lceil\log_2(2A)\rceil$, $q_*=\lceil\log_2(a/A)\rceil$, $H=p_*+q_*$ and $r=\lfloor p_*q_*/H\rfloor$. The formal ratio is the same $\lambda=1/(s+1/L)$ as in the paper. Lean takes $l=\lceil ML\rceil$ and $n=\lceil(L+30\log L)/\log\lambda\rceil$. Its grade ceiling $H^2l^{10}$ in bits is bounded by $p_*\lambda^n$. The actual tree uses only part of this allowance.
2. [Normal](PierceQuarter/Normal.lean), [Runs](PierceQuarter/Runs.lean) and [Cells](PierceQuarter/Cells.lean) use $2^{r+10}$ equal cells. $B$ can be the real left endpoint of a cell. The variables are $X=x/B$ and $Y=y/C$ with $C=a/B$. The errors from one are at most $2^{-r-5}$ and the link is $XY=1-X'/C$. The property `Scaled` records that multiplying each evaluated monomial by its own positive factor recovers integers. That factor is at most two raised to the ordinary bit weight. The starting coordinate $X_0$ is still injective. The paper works directly with integer columns and the minimum of the block.
3. [Order](PierceQuarter/Order.lean), [Powers](PierceQuarter/Powers.lean) and [Grades](PierceQuarter/Grades.lean) use ordinary bit weight $w=p_*u+q_*v$ and secondary cost $2j+h$. The one-position grade is $w+2000l(2j+h)$. In the paper the corresponding expression in base $a$ is $pu+qv+\tau(2j+h)$. The proof needs enough separation to pay for binomial coefficients and enough room to shift a factor along the window. In Lean the latter is `Profile.price_cap` with margin 20 bits. `Profile.level` is the geometric sum $\sigma$. `Profile.mass` equals $\lambda\sigma-W$ where $W$ is the sum of ordinary bit weights across positions.

### Duality and minors

4. [Moments](PierceQuarter/Moments.lean), [Center](PierceQuarter/Center.lean), [Transfer](PierceQuarter/Transfer.lean) and [Dual](PierceQuarter/Dual.lean) give `Profile.dual`. Instead of taking suprema, the predicates `Low` and `All` give pointwise bounds for every monomial. For input low-moment bound $A_0$ and norm bound $V_0$, the output bound is

$$
  2^n A_0 + 2^{(4n+2)H-\lambda S} V_0,
  \qquad 0\le S\le\min(H^{20},p_*\lambda^n),\quad n\le100l.
$$

Each normalised moment is divided by $2^{\lambda\sigma-W}$. The inner induction in `Profile.head_bound` is on $2j+h$. This also includes the mixed powers, for which removing a pair strictly decreases that cost. `Profile.one_pure` applies the outer induction after centring. The very large weight case begins above $2H^{200}$. The paper instead inducts on $j$ for pure powers and handles all pairs by (4.2).

5. [Representatives](PierceQuarter/Representatives.lean) uses `small_rep`, a norming functional on the quotient with the supremum norm and an approximate representative within a factor two. This uses Hahn–Banach from Mathlib. The paper avoids that theorem by Euclidean projection and a $\sqrt a$ loss. Lean applies the dual estimate at $\lfloor\sigma\rfloor$. Rounding costs at most $\lambda\le H$ bits after normalisation. Restoring integrality and allowing the factor two gives the column bound $2^{(4n+3)H+1}$.
6. [Minors](PierceQuarter/Minors.lean) minimises the sum of floored grades among nonzero minors on selected rows. Every multilinear term with a lower correction then vanishes. The paper's greedy choice uses the unrounded grade. Both constructions give the full-rank minor after the columns have been bounded on the entire row set. Lean's `Good` also allows repeated indices in a restriction.

### Dimension, splitting and summation

7. [Reduction](PierceQuarter/Reduction.lean) rules out a **pair** at the last position under the weaker cap $p_*\lambda^n$, since a pair costs at least $H\lambda^n$. It allows a final pure power. [Counting](PierceQuarter/Counting.lean) uses both signs and a possibly redundant zero symbol and bounds the log of the number of words by

$$
  (n+1)\log(4M)+\frac{n(n+1)}2\log\lambda .
$$

This explains the shifted triangular sum compared with Lemma 5.2. `Length.sharp` bounds it by $L^2/(2\log(1/s))+81M^3 L\log L$.

8. [Annuli](PierceQuarter/Annuli.lean), [Blocks](PierceQuarter/Blocks.lean) and [Tree](PierceQuarter/Tree.lean) prove a version of Lemma 2.1 with a power normalised at the outer radius and powers of two in the determinant estimates. The two retained fractions are each at least $l/(l+1)$. The proof uses a fixed depth $4\cdot10000l^2$ and pays $160000l+3$ bits beyond a dimension bound of $2^d$. If there were too many rows, `sample` would select precisely $2^{d+160000l+3}+1$ of them. [WindowBound](PierceQuarter/WindowBound.lean) proves that the total grade increase fits within the ceiling. `Window.local_bound` counts starts. `Band.cell_bound` then allows for the last $n$ positions.
9. [Interval](PierceQuarter/Interval.lean), [Dyadic](PierceQuarter/Dyadic.lean), [Global](PierceQuarter/Global.lean), [Estimates](PierceQuarter/Estimates.lean) and [Corollaries](PierceQuarter/Corollaries.lean) finish the argument. The formal proof uses $\log u\le u-1$ to get a one-sided comparison of the local coefficient with its central value plus $10|s-1/2|$. A square and $L^4\le N$ leave an additive 25 in the exponent. The proof uses $10^6M^3$ for the local error constant and $10^9+3$ for the global one. Its sufficient size condition $L\ge10^9 M$ illustrates why these witnesses have little numerical use. The public statements quantify over constants and thresholds without prescribing these values.

## What still needs independent judgement

* The kernel checks apply to the six formal claims. They do not validate the exposition, the motivating Laurent-polynomial discussion, or the precise numerical constants used only in the paper's auxiliary statements. In particular, check the real-variable normalisation and the projection argument on their own merits.
* There is no claim of an optimal second term, an absolute $O(a^{1/4})$ bound, a fixed saving below $1/4$ or the conjectured $O((\log a)^2)$. The paper gives no asymptotic formula or matching lower bound.
* The [literature review](LITERATURE.md) identifies the comparisons that could be checked. Priority and completeness of search remain uncertain. The [finite checks](scripts/check_math.py) test algebra and indexing on examples only.
