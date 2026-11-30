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

## Counting output roots

Let $P$ bound the positive output root and $D$ bound the exponent. Let $E(P,D)$ count the distinct prime roots attained by arbitrary inputs at some exponent $3\le d\le D$. Let $S(P,D)$ count the distinct positive integer roots attained by equal inputs in the same range. If $D=D(P)\le C P^a$ eventually, with $C>0$ and $0\le a<1/2$, then

$$
\frac{E(P,D(P))}{\pi(P)}\longrightarrow 0,\qquad
\frac{S(P,D(P))}{\pi(P)}\longrightarrow 0 .
$$

The second numerator includes composite roots. In particular, the positive integers $m$ for which $\pi(x^4)=m^2$ at some $x\ge2$ have natural density zero. The quartic prime-root result allows unequal inputs of arbitrary size. These statements count distinct roots, so arbitrarily large or repeated input witnesses do not change the bounds. [Lean proof](RootDensity.lean)

To see the counting mechanism, fix $b>1/2$. Chebyshev's lower estimate implies $\pi(t)\ge t^{1/(2b)}$ for every sufficiently large $t$. Order the inputs by their counts and write $u=\pi(x^d)$ for the smaller count. In a solution, $u^2\le P^d$. Combining the inequalities gives $x\le P^b$ above the Chebyshev threshold. The small inputs can be included by adding a constant $A_b$ to this bound. [Chebyshev's inequality in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L812)

If the root is prime, then $u>1$ divides $p^d$, so its smallest prime factor recovers $p$. On the diagonal, $u^2=z^d$ determines $z$ uniquely from $(x,d)$. Each class therefore contains at most $(A_b+\lfloor P^b\rfloor)D$ roots. Choose $b>1/2$ with $a+b<1$, and then $a+b<t<1$. Chebyshev's bound $\pi(P)\ge P^t$ for all sufficiently large $P$ proves both limits. For example, this conclusion applies simultaneously to every exponent from 3 through $\lfloor P^{1/4}\rfloor$. [Cardinality and limit theorems](RootDensity.lean)

### Composite roots with a fixed coefficient

Fix a positive integer $c$ such that $\pi(x^4)$ divides $c^4$ for no $x\ge2$. Then the proportion of primes $p\le P$ for which $(cp)^4$ is attained by **any** two inputs tends to zero. The coefficient $c=2$ satisfies the hypothesis because $\pi(2^4)=6$ does not divide 16 and $\pi(3^4)=22>16$. Lean proves this instance directly. [Cofactor theorem and the $2p$ case](RootDensity.lean)

Here is what makes the transfer work. Denote the smaller count by $u$. If it could occur for two different primes $p,q$, it would divide both $(cp)^4$ and $(cq)^4$. Their greatest common divisor is $c^4$ because $p$ and $q$ are distinct primes. This would force $u$ to divide $c^4$. Thus each smaller input can account for at most one prime parameter. For $p\le P$, that input satisfies $x\le A+(cP)^{2/3}$. Dividing the resulting count by $\pi(P)$ proves the limit.

The earlier target $(10^{10})^4=10^{40}$ supplies a larger coefficient. Its 841 possible smaller factors all fall strictly between the counts at consecutive fourth powers. These factors include **all 441 divisors of $10^{20}=(10^5)^4$**. Therefore $c=100{,}000$ satisfies the cofactor hypothesis, as does every divisor of $100{,}000$. Such divisors are exactly $2^i5^j$ with $0\le i,j\le5$. There are 36 of them. Since a finite union of sets of relative density zero still has relative density zero, for almost every prime $p$ all 36 target roots $cp$ are simultaneously excluded. [Factor pairs and interval endpoints](ten-billion-factor-pairs.csv) · [Certificate verifier](check_ten_billion.py)

The verifier enumerates all smaller divisors, checks every displayed endpoint at 192-bit precision, and then checks the strict inequalities a second way at 256 bits. The second pass uses the exact prefix for small inputs and Johnston's Proposition 3.1 for the other endpoints. The 531 distinct endpoints in the exact prefix were also recounted with Deleglise–Rivat in primecount 7.10. The certificate is numerical evidence with rigorous bounds. Lean checks that consecutive-input inequalities imply the divisor hypothesis and then proves the density conclusion. With python-flint installed, run the following command from this directory. [Johnston, Proposition 3.1](https://link.springer.com/article/10.1007/s11139-022-00616-x)

~~~sh
python3 check_ten_billion.py
python3 check_ten_billion.py --primecount /path/to/primecount
~~~

### Consecutive excluded roots

For every sufficiently large integer $n$, the interval $[n^8,2n^8)$ contains **$n$ consecutive integer roots** with no equal-input solution for any $3\le d\le n$. Any prime root in the same block also has no solution with arbitrary inputs in that exponent range.

Take $b=5/8$. At $P=2n^8$, either exceptional set has at most $(A_b+2n^5)n$ elements. Partition the interval into $n^7$ disjoint blocks of length $n$. For large $n$ the union of both exceptional sets has fewer than $n^7$ elements, so at least one block misses the union. [Lean theorem on consecutive exclusions](RootDensity.lean)

### Density of equal inputs under the Riemann hypothesis

Assume the Riemann hypothesis for the Riemann zeta function. For $X<n\le2X$, the fractional parts of $s_n=\sqrt{\pi(n^4)}$ have discrepancy $O((\log X)^{-1/6})$ as $X\to\infty$. Here discrepancy is the largest difference, over subintervals of $[0,1)$, between the observed fraction and the interval length. Consequently the number of inputs $2\le n\le X$ giving a square is $O(X/(\log X)^{1/6})$. This written argument allows both finitely and infinitely many square hits.

**Sampling the prime-count error.** Write $\psi(t)=\sum_{p^j\le t}\log p$, set $\delta=X^{-3}$, and take $t=n^4$ with $X<n\le2X$. Averaging $\psi$ over $[t,(1+\delta)t]$ changes it by at most $(\delta t+1)\log(2t)$. The average of the main term changes by $\delta t/2$. The integrated von Mangoldt formula therefore gives, uniformly on this block,

$$
\frac{\psi(t)-t}{\sqrt t}=-\sum_\rho a_\rho e^{i\gamma\log t}+O(1),
\qquad
a_\rho=\frac{(1+\delta)^{\rho+1}-1}{\delta\,\rho(\rho+1)}.
$$

Here RH gives $\rho=1/2+i\gamma$. For $U\le|\gamma|<2U$ with $U\ge1$, integration of $(1+u)^\rho$ on $[0,\delta]$ and the absolute bound on the numerator give $|a_\rho|\ll b_U/U$, where $b_U=\min(1,(\delta U)^{-1})$. The series converges absolutely for each fixed block. The constant and trivial-zero terms in the averaged formula are bounded. [Integrated formula and endpoint convention](integrated-bound.md#bounding-the-primitive) · [Dudek, equation (3) and Lemma 4](https://arxiv.org/pdf/1402.6417#page=3)

Let $S_U(v)$ denote the sum on one dyadic range. The zero-counting formula gives $O(\log(2U))$ ordinates per unit interval in this range, counted with multiplicity. On any interval $I$ of fixed length, enlarging the integral by a smooth majorant of $1_I$ gives

$$
\int_I \left|\sum_\gamma c_\gamma e^{i\gamma v}\right|^2dv
\ll \log(2U)\sum_\gamma |c_\gamma|^2 .
$$

Indeed the Fourier transform of a translated smooth majorant is bounded in modulus by $C(1+|u|)^{-2}$, with $C$ independent of the translate. The matrix with entries $(1+|\gamma-\gamma'|)^{-2}$ has row sums $O(\log(2U))$. Using $2|ab|\le |a|^2+|b|^2$ gives the displayed bound, including repeated zeros. Thus $\|S_U\|_{L^2(I)}\ll b_U\log(2U)/\sqrt U$ and $\|S'_U\|_{L^2(I)}\ll b_U\sqrt U\log(2U)$. [Zero-count estimate](https://arxiv.org/abs/2412.15470)

The sample points $v_n=4\log n$ are separated by $\gg X^{-1}$ and lie in an interval of length $4\log2$. Put disjoint intervals of length $c/X$ about them inside a fixed-length enlargement $I$. Averaging $|S_U|^2$ on each small interval and integrating its derivative gives

$$
\sum_n |S_U(v_n)|^2
\ll X\|S_U\|_{L^2(I)}^2+\|S_U\|_{L^2(I)}\|S'_U\|_{L^2(I)} .
$$

The square root is $\ll b_U\log(2U)(\sqrt{X/U}+1)$. Sum these norms over $U=1,2,4,\ldots$ by the triangle inequality. The terms with $\sqrt{X/U}$ sum to $O(\sqrt X)$. The other terms sum to $O((\log X)^2)$ through $U=\delta^{-1}$, and to $O(\log X)$ above it. Hence $\sum_{X<n\le 2X}|(\psi(n^4)-n^4)/n^2|^2\ll X$.

**Passing to square roots.** Put $\theta(t)=\sum_{p\le t}\log p$. Chebyshev's bound gives $\psi(t)-\theta(t)=O(\sqrt t)$ by summing over the higher prime powers. The preceding discrete mean-square estimate therefore holds for $\theta$ too. Under RH the integrated explicit formula also gives $\int_2^u(\psi(t)-t)\,dt=O(u^{3/2})$ since $\sum_\rho|\rho(\rho+1)|^{-1}<\infty$. Subtracting the prime powers gives the same bound for the primitive of $\theta(t)-t$. Integration by parts against $1/(t\log^2 t)$ now yields

$$
\pi(u)-\operatorname{li}(u)=
\frac{\theta(u)-u}{\log u}+O\!\left(\frac{\sqrt u}{\log^2 u}\right).
$$

For $f(y)=\sqrt{\operatorname{li}(y^4)}$ the denominator $s_n+f(n)$ is $\gg X^2/\sqrt{\log X}$ throughout the block. Dividing the prime-count error by this denominator and applying the discrete estimate gives

$$
\frac1X\sum_{X<n\le2X}|s_n-f(n)|^2\ll\frac1{\log X}.
$$

**Fractional parts.** With $L=\log y$ and $A=\operatorname{li}(y^4)$, we have $A\sim y^4/(4L)$, $A'=y^3/L$ and $A''=y^2(3/L-1/L^2)$. Differentiating $\sqrt A$ gives $f''(y)\sim 1/\sqrt L$. For $h\ge1$, the second derivative estimate for $h f$ bounds its normalized exponential sum on the block by

$$
\ll \sqrt h\,(\log X)^{-1/4}+\frac{(\log X)^{1/4}}{X\sqrt h}.
$$

Replacing $f(n)$ by $s_n$ changes the normalized sum by $O(h/\sqrt{\log X})$, by Cauchy–Schwarz and $|e^{2\pi i u}-e^{2\pi i v}|\le2\pi|u-v|$. In the Erdős–Turán inequality use $1\le h\le H=\lfloor(\log X)^{1/6}\rfloor$. The resulting discrepancy is
$O(H^{-1}+\sqrt H(\log X)^{-1/4}+(\log X)^{1/4}/X+H/\sqrt{\log X})$. This proves the stated bound. The fraction of exact integer values is at most the discrepancy, by taking intervals $[0,\varepsilon)$ and letting $\varepsilon$ decrease to zero. Dyadic summation gives the bound up to $X$. [Second derivative estimate](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős and Turán, Theorem I](https://users.renyi.hu/~p_erdos/1948-02.pdf)

### Separation of square-indexed prime gaps

Write $q_j$ for the $j$th prime, starting with $q_1=2$. A diagonal quartic solution with positive root $m$ is equivalent to a fourth power in $[q_{m^2},q_{m^2+1})$. For every fixed real $0\le g<1/2$, there is a threshold such that, if two square indices $m^2<n^2$ beyond it both have this property, then

$$
n-m>m^g .
$$

For $g=1/3$, a hit at a sufficiently large root $m$ excludes the next $\lfloor\sqrt[3]{m}\rfloor$ integer roots on the diagonal. The threshold is existential. [Exact gap equivalence and spacing proof](QuarticSearch.lean)

The analytic input is Guth and Maynard's Corollary 1.3. For $X^{3/4}\le H\le X^{7/8}$ it implies $\pi(X+H)-\pi(X)\ge H/(2\log X)$ uniformly for sufficiently large $X$. Their lower endpoint is $X^{17/30+\varepsilon}$ and their upper endpoint is $X^{0.99}$. One may take $\varepsilon=1/30$. The error divided by the main term tends to zero. Lean states this half-main-term bound explicitly as a premise and proves its specialization and the spacing conclusion. The output-root counting and block theorems above are proved directly from Mathlib. [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2) · [Published paper](https://annals.math.princeton.edu/2026/203-2/p06)

Indeed, put $F(x)=\pi(x^4)$ and $H=(x+1)^4-x^4$. The bound at $X=x^4$ gives $F(x+1)-F(x)\ge x^3/(2\log x)$ eventually. If $F(x)=m^2$ and a later input gives $n^2$, with $n-m\le m^g$, then $F(x+1)-F(x)\le (n-m)(n+m)\le3m^{1+g}$. Since $m\le2x^2$, this is at most $12x^{2+2g}$. For $g<1/2$, the prime-count lower bound eventually exceeds that quantity. The contradiction proves separation.

The scale can also be read from the full short-interval asymptotic. It gives $F(x+1)-F(x)\sim x^3/\log x$. The prime number theorem gives $F(x)\sim x^4/(4\log x)$, and the same equivalent holds for $F(x+1)$. Dividing the increment by $\sqrt{F(x+1)}+\sqrt{F(x)}$ shows that $\sqrt{F(x+1)}-\sqrt{F(x)}\sim x/\sqrt{\log x}$. Taking integer parts changes the difference by less than one. This last asymptotic is a written deduction. The formal spacing theorem gives the displayed power bound for square hits. The existence of even a single diagonal hit is still open. [Short-interval asymptotic](https://arxiv.org/pdf/2405.20552#page=2) · [Prime-count estimates of Rosser and Schoenfeld](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)
