# Density of solutions for each exponent

Fix an integer $d\ge3$. Among the ordered pairs $2\le x,y\le N$, the fraction
for which $\pi(x^d)\pi(y^d)$ is a $d$th power tends to zero as $N\to\infty$.
The same limit holds in rectangles $[2,M(N)]\times[2,N]$ after division by
$M(N)N$, for every eventually positive choice of $M(N)$. Either input equal
to one gives prime count zero and cannot give a positive root in Sun's
equation. [Lean proof](PowerPairDensity.lean) · [Original conjecture](https://oeis.org/A262700)

Write $P=\pi(N^d)$. For a positive multiplier $u$, let $b$ be the product of
$p^{\lceil e/d\rceil}$ over prime powers $p^e$ exactly dividing $u$. If
$uv=z^d$, divisibility forces $b\mid z$. Writing $z=bt$ gives
$v=Ct^d$, with the positive integer $C=b^d/u$. Every such partner $v\le P$
has $t\le\lfloor P^{1/d}\rfloor$, uniformly in $u$.

For all sufficiently large $y$, there is a prime in $(y^d,(y+1)^d]$.
The short-interval theorem of Baker, Harman and Pintz applies at
$w=(y+1)^d$, and $w^{21/40}\le(y+1)^{d-1}<(y+1)^d-y^d$. Consequently
$y\mapsto\pi(y^d)$ increases strictly from some $A$ onward. Each $t$ then
recovers at most one partner input. The rectangle contains at most
$M(A+1+\lfloor P^{1/d}\rfloor)$ ordered solution pairs. Chebyshev's upper
bound gives $P=O_d(N^d/\log N)$ and proves the limit. Lean checks the argument
with the published short-interval theorem stated explicitly as its premise.
[Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1) · [Cardinality and limit theorems](PowerPairDensity.lean)

## A sharper bound in squares

Let $B_d(N)$ count the ordered solutions in the square. The following counting
argument gives a sharper rate for every fixed $d\ge3$.

$$
B_d(N)=O_d\!\left(\frac{N^2(1+\log\log N)^{d-1}}{(\log N)^{2/d}}\right).
$$

In the quartic case the denominator is $\sqrt{\log N}$ and the numerator
contains the third power of $1+\log\log N$. This rate has the written proof
below. The formal density theorem uses the per-input estimate above.

At most $2AN$ pairs have an input below $A$. All other inputs give distinct
positive counts at most $P$. Write each count uniquely as $h t^d$, where every
nonzero prime exponent of $h$ is between $1$ and $d-1$. Let $m_h$ count these
inputs. Then $m_h\le(P/h)^{1/d}$ and $\sum_h m_h\le N$.

For $h=\prod p^{e_p}$, put $r=\prod_{p\mid h}p$ and
$h'=\prod_{p\mid h}p^{d-e_p}$. Empty products have value one. A count in class
$h$ can pair exactly with a count in class $h'$, and $hh'=r^d$.
The map $h\mapsto h'$ is an involution. The number of tail pairs is
$\sum_h m_hm_{h'}$.

Fix $R\ge1$. For $r\le R$, each term is at most $P^{2/d}/r$.
A given squarefree $r$ has $(d-1)^{\omega(r)}$ possible classes. This is the
number of ordered $(d-1)$-tuples with product $r$, since each prime may be
assigned to any one factor. Their total contribution is bounded by

$$
P^{2/d}\sum_{\substack{r\le R\\r\text{ squarefree}}}\frac{(d-1)^{\omega(r)}}r
\ \le\ P^{2/d}\left(\sum_{n\le R}\frac1n\right)^{d-1}
\ \le\ P^{2/d}(1+\log R)^{d-1}.
$$

For $r>R$ one of $h,h'$ is at least $r^{d/2}$, so its class contains at most
$P^{1/d}/\sqrt R$ counts. It follows that
$m_hm_{h'}\le(P^{1/d}/\sqrt R)(m_h+m_{h'})$. Summing over the involution
gives at most $2NP^{1/d}/\sqrt R$ such ordered pairs.

Combining these bounds and taking $R=(\log N)^{2/d}$ gives the stated rate.
