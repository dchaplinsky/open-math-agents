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

The following argument is phrased as an implication from the classical Riemann hypothesis. The next section supplies the source for that theorem and strengthens the exponent. For $X<n\le2X$, the fractional parts of $s_n=\sqrt{\pi(n^4)}$ have discrepancy $O((\log X)^{-1/6})$ as $X\to\infty$. Here discrepancy is the largest difference, over subintervals of $[0,1)$, between the observed fraction and the interval length. Consequently the number of inputs $2\le n\le X$ giving a square is $O(X/(\log X)^{1/6})$. This written argument allows both finitely and infinitely many square hits.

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
$O(H^{-1}+\sqrt H(\log X)^{-1/4}+(\log X)^{1/4}/X+H/\sqrt{\log X})$. This proves the stated bound. The fraction of exact integer values is at most the discrepancy, by taking intervals $[0,\varepsilon)$ and letting $\varepsilon$ decrease to zero. Dyadic summation gives the bound up to $X$. [Second derivative estimate](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán inequality, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

### A power saving for equal inputs

Write $s_n=\sqrt{\pi(n^4)}$ and $L=\log X$. For integer $X$ tending to infinity, the discrepancy of the fractional parts of $s_n$ on $X<n\le2X$ satisfies

$$
D_X\ll (X L^{3/2})^{-1/7}.
$$

In particular the number of $2\le n\le X$ for which $\pi(n^4)$ is a square is $O(X^{6/7}(\log X)^{-3/14})$. This holds over the full range of inputs. It permits an isolated hit and even infinitely many hits. The analytic argument below is a written proof. It uses the classical Riemann hypothesis, proved by Levent Alpöge and certified by the Lean FRO and Mathlib Initiative on November 21, 2026. Andrew Sutherland records independent checks of the shorter proof, including comparison with Mathlib's statement. The finite squared-error inequality used to bound square hits has a separate Lean proof in this evidence tree. [RH certification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Independent verification](https://math.mit.edu/~drew/shortgrh/) · [Finite transfer lemma](SquareError.lean)

**A smooth approximation.** Set $T=\sqrt X$ and $t=n^4$. All sums over $\rho=1/2+i\gamma$ count zeros with multiplicity and include both signs. Define

$$
R_T(v)=\psi(v)-v+\sum_{|\gamma|\le T}v^\rho/\rho,\qquad
H_T(v)=v-\sqrt v-\sum_{|\gamma|\le T}v^\rho/\rho.
$$

Use the average over $[t,(1+\delta)t]$ from the preceding proof, with $\delta=X^{-3}$. Keeping its remainder after division by $\sqrt t$ gives $O((\delta t+1)\log(2t)/\sqrt t)$. This accounts for the change in $\psi$, the change in the main term and the bounded constant and trivial-zero terms. For $|\gamma|\le T$ the smoothed coefficient is $a_\rho=(\delta\rho)^{-1}\int_0^\delta(1+u)^\rho\,du$. The derivative of $(1+u)^\rho$ has modulus at most $|\rho|$, so $|a_\rho-1/\rho|\le\delta/2$. Replacing all these coefficients costs $O(\delta T\log(2T))$. [Averaged explicit formula](integrated-bound.md#bounding-the-primitive) · [Dudek, equation (3) and Lemma 4](https://arxiv.org/pdf/1402.6417#page=3)

Apply the preceding sample estimate only to $T<|\gamma|$. On $U<|\gamma|\le2U$ the root mean square over the $X$ inputs is at most a constant times

$$
\min(1,(\delta U)^{-1})\log(2U)(U^{-1/2}+X^{-1/2}).
$$

Sum over $U=T,2T,4T,\ldots$. The first terms sum to $O(\log(2T)/\sqrt T)$. Splitting the second sum at $\delta^{-1}$ gives $O(L^2/\sqrt X)$. Both smoothing errors above are smaller. Thus

$$
\left(\frac1X\sum_{X<n\le2X}
 \left|\frac{R_T(n^4)}{n^2}\right|^2\right)^{1/2}
 \ll \frac{\log(2T)}{\sqrt T}+\frac{L^2}{\sqrt X}.
$$

**Passing from $\psi$ to $\pi$.** The integrated explicit formula at $2$ and $u$ gives, uniformly for $u\ge2$ and $T\ge2$,

$$
\left|\int_2^u R_T(v)\,dv\right|
 \ll u^{3/2}\frac{\log(2T)}{T}+u.
$$

Indeed the absolute sum of $|\rho(1+\rho)|^{-1}$ over $|\gamma|>T$ is $O(\log(2T)/T)$ by the zero count. The linear and trivial-zero terms contribute $O(u)$. Write $D_T(v)=\theta(v)-H_T(v)$. The prime-power identity $\psi(v)-\theta(v)=\sum_{j\ge2}\theta(v^{1/j})$, the bound $\theta(w)=w+O(\sqrt w\log^2(2w))$ at $w=\sqrt v$, and $\theta(w)\ll w$ for the remaining terms imply $D_T(v)=R_T(v)+O(v^{1/3}\log^2(2v))$. [Explicit bound for $\theta$, Theorem 1.2](https://arxiv.org/pdf/2312.05628#page=2)

Define the real-valued center for $y^4\ge2$ by

$$
C_T(y)=\frac{H_T(2)}{\log2}+
 \int_2^{y^4}\frac{H'_T(v)}{\log v}\,dv .
$$

Partial summation gives exactly $\pi(t)-C_T(n)=D_T(t)/\log t+\int_2^t D_T(v)/(v\log^2v)\,dv$. Integrating the primitive estimate by parts against the decreasing weight $1/(v\log^2v)$ bounds this last integral by

$$
O\!\left(\frac{\sqrt t\log(2T)}{T\log^2t}
           +t^{1/3}\log^2(2t)+1\right).
$$

For the first term one uses $\int_2^t v^{-1/2}/\log^2v\,dv\ll\sqrt t/\log^2t$. The linear term in the primitive contributes $O(1)$ since $\int_2^\infty dv/(v\log^2v)$ converges.

**Curvature of the center.** Write $u=\log y$. Uniformly on $X\le y\le2X$, the function $e^{-4u}(C_T(e^u)-\operatorname{li}(e^{4u}))$ and its first three $u$-derivatives are $O(X^{-2}(1+T)^3\log(2T))$. To see the derivative bounds, differentiate the defining integral once. The integrand of the difference has numerator $-1/(2\sqrt v)-\sum_{|\gamma|\le T}v^{\rho-1}$. The chain rule contributes $4v$ at the first differentiation. The next two differentiations cost at most two factors of $1+T$. There are $O(T\log(2T))$ zeros and $|v^\rho|=\sqrt v$. For the undifferentiated term, integrate the absolute bound $O((1+T\log(2T))/\sqrt v)$ from $2$ and include $H_T(2)=O(1+\log^2(2T))$. With $T=\sqrt X$ the resulting error, even after three derivatives, is $O(X^{-1/2}L)$.

For $B(u)=e^{-4u}\operatorname{li}(e^{4u})$ and $g=\sqrt B$, integration by parts gives $B(u)=\sum_{k=0}^{j-1} k!/(4u)^{k+1}+O_j(u^{-j-1})$ for every fixed $j$. The identity $B'=1/u-4B$ gives expansions of the derivatives by substitution to the required order. It follows that $g'=-1/(4u^{3/2})+O(u^{-5/2})$, $g''=O(u^{-5/2})$, and $g'''=O(u^{-7/2})$. The bounds on the perturbation and $B\asymp L^{-1}$ preserve these estimates for $g_T(u)=\sqrt{e^{-4u} C_T(e^u)}$ throughout the block. In particular $C_T(y)\asymp X^4/L$ and $f(y)=\sqrt{C_T(y)}=y^2g_T(\log y)$ satisfies, uniformly,

$$
f'''(y)=\frac{2g_T'+3g_T''+g_T'''}y
       =-\frac{1+O(L^{-1})}{2y(\log y)^{3/2}} .
$$

The square-root denominator $s_n+f(n)$ is $\gg X^2/\sqrt L$. Dividing the partial-summation identity by this denominator and using the discrete estimate with $T=\sqrt X$ gives

$$
\frac1X\sum_{X<n\le 2X}|s_n-f(n)|^2\ll X^{-1/2} L .
$$

**Counting near integers.** For $h\ge1$ put $\lambda=h/(XL^{3/2})$ and $S_h=\sum_{X<n\le2X}\exp(2\pi i h f(n))$. The second derivative of $h(f(y+r)-f(y))$ has fixed sign and magnitude comparable to $r\lambda$ on its domain. The second-derivative bound for the correlation sum is $O(X\sqrt{r\lambda}+(r\lambda)^{-1/2})$. Van der Corput differencing with $R$ shifts gives

$$
 |S_h|^2/X^2\ll R^{-1}+\sqrt{R\lambda}+
                       (X\sqrt{R\lambda})^{-1}.
$$

Take $H=\lfloor(XL^{3/2})^{1/7}\rfloor$ and $R\asymp\lambda^{-1/3}$. For $1\le h\le H$ and large $X$, this gives $1\le R<X$ and $|S_h|/X\ll\lambda^{1/6}+X^{-1/2}\lambda^{-1/6}$. The Erdős–Turán inequality bounds the discrepancy of $f$ by $O(H^{-1}+\sum_{h\le H}|S_h|/(hX))$. The two contributions to the sum are $O((H/(XL^{3/2}))^{1/6})$ and $O(X^{-1/3}L^{1/4})$. Hence $D_f\ll (XL^{3/2})^{-1/7}$. [Second derivative test and differencing, §§3.1 and 3.3](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Montgomery and Vaughan, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

For an arc on the unit circle enlarge or shrink both ends by $\epsilon$. The two counts for $f$ bound the count for $s_n$ up to the fraction with $|s_n-f(n)|>\epsilon$, which is $O(X^{-1/2}L/\epsilon^2)$. Enlarging an arc changes its length by at most $2\epsilon$ and a wrapped arc splits into at most two intervals. Taking $\epsilon=X^{-1/6} L^{1/3}$ makes both error terms $o((XL^{3/2})^{-1/7})$. This proves the asserted discrepancy. An integer value has fractional part zero. Letting the length of $[0,\eta)$ decrease to zero therefore bounds the fraction of hits by $D_X$. Summation over dyadic blocks gives the stated bound up to $X$. The same estimates hold with an endpoint rounded to the nearest integer, introducing $O(1)$ inputs per block.

There are also guaranteed near misses on **both** sides of integers. In every sufficiently large block $X<n\le2X$, $(1+o(1))X^{6/7}$ values of $s_n$ lie strictly between an integer and $X^{-1/7}$ above it, and the same number lie strictly below an integer by less than $X^{-1/7}$. Indeed the length of either arc is $X^{-1/7}$ while the discrepancy is $o(X^{-1/7})$, including the mass at either endpoint. At these inputs the prime count differs from a square by a positive amount $O(X^{13/7}/\sqrt L)$. The assertion about proximity leaves exact equality open.

**A limitation of a fixed smooth enclosure.** For fixed $c>0$, consider $C(n)=\operatorname{li}(n^4)$ and the interval $[C(n)-c n^2/\log(n^4),C(n)]$. The number of these intervals containing a square for $X<n\le2X$ is asymptotic to $cX/(4\sqrt{\log X})$. The same conclusion holds for any fixed real perturbation $C(y)-\operatorname{li}(y^4)$ whose $j$th derivatives are $O(y^{4-\eta-j})$ for some $\eta>0$ and $0\le j\le3$, for example a fixed finite sum of the zero corrections in the center above. The curvature and discrepancy argument for $\sqrt C$ uses only calculus and exponential sums for such a fixed perturbation. The square-root width of the interval is

$$
\frac{c n^2/\log(n^4)}
 {\sqrt{C(n)}+\sqrt{C(n)-c n^2/\log(n^4)}}
 =\frac{c(1+o(1))}{4\sqrt{\log X}}
$$

uniformly on the block. Sandwich its width between two constant multiples tending to this equivalent and apply the discrepancy bound at the origin. Thus a test using only this particular type of enclosure necessarily leaves candidates on every sufficiently large block.

### Square classes and prime moduli

For each positive integer $d$ and each $\varepsilon>0$ the number of inputs $2\le n\le X$ with $\pi(n^4)=d m^2$ for some integer $m$ satisfies

$$
\sup_{d\ge1}\#\{2\le n\le X:\ \pi(n^4)=dm^2\text{ for some }m\}
\ll_\varepsilon X^{16/19+\varepsilon}.
$$

In particular this bounds the number of possible equal-input counterexamples to Sun's conjecture. For every $\varepsilon>0$, any sufficiently large block $X<n\le2X$ contains a run of $\gg_\varepsilon X^{3/19-\varepsilon}$ consecutive inputs with no square hit, by dividing the block into gaps between hits. The uniform estimate also bounds the number of ordered pairs $2\le x,y\le X$ for which $\pi(x^4)\pi(y^4)$ is a fourth power by $O_\varepsilon(X^{35/19+\varepsilon})$. For fixed $x$, a necessary condition on $y$ is that the two counts have the same squarefree part. Apply the uniform bound with that part as $d$ and sum over $x$. For the diagonal equation, the number of possible output roots $m\le P$ is $O_\varepsilon(P^{8/19+\varepsilon})$. Indeed $\pi(n^4)\le P^2$ implies $n\ll P^{1/2}(\log(2P))^{1/4}$ by the prime number theorem. Apply the input estimate with a smaller positive exponent allowance to absorb the logarithm.

**Proof of the uniform estimate.** On $X<n\le2X$ put $L=\log X$ and $s_n=\sqrt{\pi(n^4)}$. The preceding explicit-formula argument, using the classical Riemann hypothesis, gives a smooth function $f$ with

$$
-f'''(t)\asymp (XL^{3/2})^{-1},\qquad
\frac{1}{X}\sum_{X<n\le2X}|s_n-f(n)|^2\ll X^{-1/2}L.
$$

Both constants are absolute. Take $X$ integral here. Robert and Sargos give the following near-integer count for a real function $g$ on $[1,X]$ with $g'''\asymp\lambda>0$. For $0<\delta<1/2$ it is

$$
\#\{1\le j\le X:\ \|g(j)\|\le\delta\}
=2X\delta+
 O_\varepsilon(X^{1+\varepsilon}\lambda^{3/19}+X^{3/4+\varepsilon})
 +O(\lambda^{-1/3}).
$$

Apply this with $g(t)=-f(X+t)/\sqrt d$, $\lambda=(X\sqrt d L^{3/2})^{-1}$ and $\delta=X^{-1/6}L^{1/3}$. If $\pi(n^4)=dm^2$, the distance to the nearest integer is at most $|s_n-f(n)|/\sqrt d$. The sum-of-squares bound gives at most $O(X^{1/2}L/(d\delta^2))=O(X^{5/6}L^{1/3}/d)$ exceptions to the test $\|g(n-X)\|\le\delta$. For $1\le d\le X^3$ the first error term is $O_\varepsilon(X^{16/19+\varepsilon})$ and $\lambda^{-1/3}\le X^{5/6}L^{1/2}$. All terms have the claimed bound. [Robert and Sargos, Corollary 2](https://www.impan.pl/shop/en/publication/transaction/download/product/81992#page=12) · [Verification of the Riemann hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

For $d>X^3$, any such $m$ is at most $4X^2/\sqrt d<4\sqrt X$. The prime count at fourth powers increases strictly for all sufficiently large $n$, as proved at the beginning of this note from the short-interval prime theorem. Each $m$ then occurs at most once in the block. The bounded initial inputs contribute an absolute constant. Summing the uniform block bounds over blocks with power-of-two endpoints gives the assertion.

**How many different squarefree parts occur?** Each count is a unique squarefree $d$ times a square. The preceding estimate shows that $X<n\le2X$ yields at least $c_\varepsilon X^{3/19-\varepsilon}$ distinct squarefree parts. Represent each part by the vector of its prime exponents modulo two. A span of dimension $r$ contains only $2^r$ vectors. Thus the rank on the block is at least $(3/19-\varepsilon)\log_2 X-O_\varepsilon(1)$. In particular, past any chosen input there are arbitrarily many independent square classes. This deduction also holds if a square occurs. The rank still tends to infinity if the inputs are restricted to primes, or to any fixed arithmetic progression of positive integers. On a sufficiently large block either restriction retains $\gg X/\log X$ inputs, and the same uniform bound applies to each square class.

**Tests with a fixed number of primes.** Fix positive integers $k,K$ and an input cutoff $N$. Choose an ordered tuple of $k$ primes independently from the primes up to $Y$. As $Y\to\infty$, the proportion of tuples for which at least $K$ distinct inputs $n>N$ have $\pi(n^4)$ a square modulo every positive power of each chosen prime tends to one.

To prove this, choose $r$ inputs beyond $N$ with independent square classes. Discard the finitely many prime divisors of twice their product when sampling primes. For a sampled prime $p$, its Legendre signs on the prime factors of the counts are uniformly distributed in the limit. Indeed, condition on $p\bmod8$. For each odd prime factor $s$, reciprocity expresses $(s/p)$ as $(p/s)$ times a fixed sign, and exactly half the nonzero residues modulo $s$ give each sign. The Chinese remainder theorem and the prime number theorem in arithmetic progressions give their joint uniformity. The sign $(2/p)$ takes each value in two of the four invertible classes modulo $8$. The map from the factor signs to the signs of the $r$ counts is surjective by independence of their square classes. Its fibers have equal size. The resulting $k$ by $r$ array of signs therefore tends to the uniform distribution on all such arrays. [Prime number theorem in arithmetic progressions, Theorem 4.12](https://kskedlaya.org/ant/chap-primes-in-ap.html)

An all-positive column gives a unit square at every chosen prime and lifts to all its powers. The number of such columns in this finite family has limiting distribution $\operatorname{Binomial}(r,2^{-k})$. The probability of fewer than $K$ tends to zero as $r\to\infty$. Taking $Y\to\infty$ first proves the assertion. One may also require the witness inputs to be prime, or to lie in any one prescribed arithmetic progression, by selecting the independent inputs from that set. Consequently any fixed-length tuples that obstruct all inputs form a set of density zero among prime tuples. The proof leaves the existence of an exceptional tuple open for $k\ge2$.

**Choosing a prime for an individual input.** Let $n=\pi(x^4)$ and $Q=8n$. If $n$ is a nonsquare then $a\mapsto(n/a)$ is a nontrivial quadratic character on the units modulo $Q$. For odd $a$ coprime to $Q$, reciprocity shows that the sign depends only on the class modulo $Q$. Choosing $a\equiv1$ or $5\bmod8$ and independently choosing square or nonsquare residues at the odd prime factors gives a negative sign at any one factor having odd exponent, and positive signs at the others. If $n$ is a square the character is identically one. Bach's bound under GRH gives a prime $p\nmid Q$, $p<3(\log Q)^2$, outside the kernel of any such nontrivial character. Hence a nonsquare count can always be certified by a single negative Legendre symbol with $p<3\log^2(8x^4)$. Here the prime is allowed to depend on $x$. A sharper numerical specialization for $x=10^{10}$ is given with the large-input bounds. [Bach's theorem](https://doi.org/10.1090/S0025-5718-1990-1023756-8) · [Coprime-prime statement and refinement](https://arxiv.org/pdf/1309.3595#page=1) · [Independent GRH verification for Dirichlet $L$-functions](https://math.mit.edu/~drew/shortgrh/) · [Large-input specialization](zero-screen.md#a-logarithmic-average-at-ten-billion)

### Two square hits a fixed distance apart

For every fixed integer $h\ge1$ there are $O_h(X^{2/3}\log(2X))$ starting inputs $2\le n\le X$ for which both $\pi(n^4)$ and $\pi((n+h)^4)$ are squares. This includes consecutive pairs when $h=1$. The argument below proves a statement about all the increments, with a bound uniform in $h$. It uses the classical Riemann hypothesis in the explicit formula. The analysis is a written proof. The equivalence between a nonzero integer increment and two square counts has a separate Lean proof. [Lean equivalence](ShiftedRoots.lean) · [Verification of the Riemann hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

Write $L=\log X$, $s_n=\sqrt{\pi(n^4)}$ and $\Delta_h s_n=s_{n+h}-s_n$. For integer $X$ sufficiently large and $1\le h\le X$, the discrepancy of the fractional parts of $\Delta_h s_n$ on $X<n\le2X$ satisfies

$$
D_{X,h}\ll \left(\frac{hL+L^3}{X}\right)^{1/3}.
$$

In particular the increments are uniformly distributed modulo one for fixed $h$, and the discrepancy still tends to zero if $h=o(X/\log X)$ is allowed to depend on the block. For all sufficiently large $n$ we have $\pi((n+h)^4)>\pi(n^4)$, uniformly for $h\ge1$, by the prime-count error bound and the main-term increase at $h=1$. For any integers $B>A\ge0$, if $\sqrt B-\sqrt A=k$ is integral then $k>0$ and $\sqrt A=(B-A-k^2)/(2k)$ is rational. A natural number with a rational square root is a square, and then $\sqrt B=\sqrt A+k$ is integral too. In either direction, two square counts always give an integer increment. The mass at zero is bounded by the discrepancy by shrinking intervals to zero. Summing the block estimates gives the fixed-$h$ bound.

**Cancellation between endpoints.** Use the Chebyshev functions $\psi$ and $\theta$ from the earlier proof, and put $U(y)=(\psi(y^4)-y^4)/y^2$. The integrated explicit formula with smoothing width $\delta=X^{-3}$, uniformly for $X\le y\le3X$, gives
$U(y)=-\sum_V S_V(4\log y)+O(L/X)$. Here $V=1,2,4,\dots$ ranges over dyadic bands of zeta-zero heights. The coefficients in $S_V$ have modulus $\ll b_V/V$ with $b_V=\min(1,1/(\delta V))$. The error follows from $(\delta y^4+1)\log(2y^4)/y^2\ll L/X$, with the constant and trivial-zero terms also covered. On any interval $I$ of fixed length containing all the sample points, the continuous derivative norm is $\|S'_V\|_{L^2(I)}\ll b_V\sqrt V\log(2V)$. The discrete norm on either set of endpoints satisfies $\|S_V(4\log(n+j))\|_{\ell^2(n)}\ll b_V\log(2V)(\sqrt{X/V}+1)$ for $j=0,h$. Both bounds follow from the separated samples and the $O(\log(2V))$ zeros per unit interval as in the earlier argument. The implied constants are uniform on the enlarged sample block. [Sampling estimates](#density-of-equal-inputs-under-the-riemann-hypothesis) · [Zero count](https://arxiv.org/abs/2412.15470)

For $V\le X/h$, integrate $S'_V$ from $4\log n$ to $4\log(n+h)$. These intervals have length $O(h/X)$ and overlap at most $h+1$ times. Cauchy–Schwarz and integration give a discrete norm of the differences at most $O(h\|S'_V\|_2/\sqrt X)$. Summing these norms over the low bands costs $O(\sqrt h L)$. For $V>X/h$ take the sum of the two endpoint norms. The terms with $\sqrt{X/V}$ sum to $O(\sqrt h L)$ by geometric decay. The remaining terms sum to $O(L^2)$ up to $X^3$ and to $O(L)$ above $X^3$ using $b_V$. Thus

$$
\|\Delta_h U(n)\|_{\ell^2(X<n\le2X)}\ll\sqrt h L+L^2 .
$$

**Passing to the square roots.** Write $F(y)=\sqrt{\operatorname{li}(y^4)}$ and $t=y^4$. On the block, $F\asymp X^2/\sqrt L$. Under RH, $\psi(t)-t$ and $\theta(t)-t$ are $O(\sqrt t\log^2t)$, and partial summation gives $\pi(t)-\operatorname{li}(t)=O(\sqrt t\log t)$. More precisely
$\pi(t)-\operatorname{li}(t)=(\theta(t)-t)/\log t+J(t)$, where $J(t)$ is a constant plus the integral of $(\theta(v)-v)/(v\log^2v)$ from 2 to $t$. Hence $J(t)=O(\sqrt t)$ and $J'(t)=O(1/\sqrt t)$ almost everywhere on this range. The prime-power decomposition gives $\psi(t)-\theta(t)=\sqrt t+O(t^{1/3}\log^2t)$. [Prime-count error bounds](https://arxiv.org/abs/2312.05628)

Set $G(y)=y^2/(2F(y)\log(y^4))$. Taylor expansion of the square root around $F(y)^2$ gives, at the integer inputs,
$$
s_n-F(n)=G(n)\bigl(U(n)-1\bigr)+\frac{J(n^4)}{2F(n)}
             +O(X^{-2/3}L^{3/2}+X^{-2}L^{7/2}).
$$
The second error bounds the quadratic remainder $(\pi(t)-\operatorname{li}(t))^2/F^3$. For $B(u)=e^{-4u}\operatorname{li}(e^{4u})$ we have $B(u)\asymp1/u$, $B'(u)=O(u^{-2})$ and $G(y)=1/(8u\sqrt{B(u)})$ with $u=\log y$. Thus $G=O(L^{-1/2})$ and $G'=O(1/(XL^{3/2}))$. Since $U=O(L^2)$, varying this coefficient across a gap $h$ costs $O(h\sqrt L/X)$ per sample. The derivative of $J(y^4)/(2F(y))$ is also $O(\sqrt L/X)$ almost everywhere, using $F'/F=O(1/X)$. Its absolute continuity lets us integrate over a gap. These two errors together have discrete norm $O(h\sqrt{L/X})\le O(\sqrt{hL})$. The Taylor remainder has norm $o(1)$ even after differencing. Combining with the estimate for $\Delta_h U$ yields

$$
\sum_{X<n\le2X}\big|\Delta_h s_n-\big(F(n+h)-F(n)\big)\big|^2\ll hL+L^3 .
$$

**Counting near integers.** Put $g(y)=F(y+h)-F(y)$. The expansion of $\operatorname{li}$ used above gives $F'''(y)\sim-1/(2y(\log y)^{3/2})$. Integrating from $y$ to $y+h$ gives $-g''(y)\asymp\lambda=h/(XL^{3/2})$ throughout the block. The second derivative test at frequency $k\ge1$ bounds the normalized exponential sum by $O(\sqrt{k\lambda}+(X\sqrt{k\lambda})^{-1})$. Erdős–Turán with cutoff $\lfloor\lambda^{-1/3}\rfloor$ then gives $D_g\ll\lambda^{1/3}+(X\sqrt\lambda)^{-1}$. Enlarge an arc at both ends by $\epsilon=((hL+L^3)/X)^{1/3}$ and use the squared-error bound. The fraction of exceptional inputs is $O((hL+L^3)/(X\epsilon^2))=O(\epsilon)$. Shrinking the arc gives the other inequality. Both terms in $D_g$ are $O(\epsilon)$ for $1\le h\le X$, and if $\epsilon\ge1/2$ the discrepancy bound is immediate. This proves the assertion. [Second derivative test, §3.1](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán inequality, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

### Runs near squares and far from squares

Let $I$ be any fixed arc modulo one of length $0<\ell<1/2$, and fix $r\ge2$. The set of starting inputs $n$ such that all $r$ consecutive values $\sqrt{\pi((n+j)^4)}$, $0\le j<r$, have fractional part in $I$ has natural density

$$
\frac{\ell^2}{r-1}.
$$

For example, the density of runs of three within $0.01$ of an integer is $1/5000$. For every fixed $r\ge2$, a proportion $1/(9(r-1))$ of starts have all $r$ fractional parts in $[1/3,2/3]$, so that each square root stays at least $1/3$ from every integer. The arc and the run length are fixed before taking the limit.

Put $F(y)=\sqrt{\operatorname{li}(y^4)}$ as above. The two coordinates $F(n)$ and $F(n+1)-F(n)$ are jointly equidistributed on the unit torus. Indeed, consider the phase $kF(y)+j(F(y+1)-F(y))$ at a fixed nonzero integer frequency $(k,j)$. If $k\ne0$, its second derivative is asymptotic to $k/\sqrt{\log y}$. When $k=0$, its second derivative is asymptotic to $-j/(2y(\log y)^{3/2})$. The second derivative test shows that every normalized exponential sum on $X<n\le2X$ tends to zero. Weyl's criterion now gives the assertion on these blocks. The corresponding natural densities follow by summing dyadic blocks and bounding the remaining initial segment. [Second derivative test, §3.1](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Weyl's criterion on a torus, Proposition 1](https://terrytao.wordpress.com/2010/03/28/254b-notes-1-equidistribution-of-polynomial-sequences-in-torii/)

For a fixed nonnegative shift $d$, Taylor's theorem and $F''=O(1/\sqrt{\log X})$ give $F(n+d)=F(n)+d(F(n+1)-F(n))+O_d(1/\sqrt{\log X})$. The earlier mean-square bound gives $s_{n+d}-F(n+d)\to0$ in mean absolute value on the block, since a fixed shift changes only its endpoints and the bound applies on a slightly enlarged block. For any fixed list of shifts $d_1,\ldots,d_r$, the limiting joint distribution of the fractional parts is therefore the distribution of

$$
(u+d_1v,\ldots,u+d_rv)\pmod1
$$

for independent uniform $u,v$ modulo one. This follows on each Fourier character by the mean absolute value estimate, then for continuous functions by uniform approximation. Each coordinate has a uniform marginal, so arc endpoints have measure zero. [Prime-count mean-square estimate](#density-of-equal-inputs-under-the-riemann-hypothesis)

For consecutive shifts translate $I$ to $[0,\ell]$. If all the progression coordinates lie there, their successive real differences are in $[-\ell,\ell]$. As $2\ell<1$, those differences all equal the same real representative $d$ of $v$. Once the first coordinate $u\in[0,\ell]$ is fixed, the whole progression lies in the interval exactly when $-u/(r-1)\le d\le(\ell-u)/(r-1)$. The range of steps has length $\ell/(r-1)$. Integrating over the first coordinate gives $\ell^2/(r-1)$.

**Growing runs with shrinking errors.** On $X<n\le2X$ put $L=\log X$, choose any fixed $0<\gamma<1/6$ and let $r=\lfloor L^\gamma\rfloor$. For any arc $I_X$ of length $\ell=L^{-\gamma}$, the number of starts for which all $r$ consecutive $s_{n+j}$ lie in $I_X$ modulo one is
$$
(1+o(1))\,\frac{X\ell^2}{r-1}=(1+o(1))\,\frac{X}{(\log X)^{3\gamma}} .
$$
For example, take $I_X=(L^{-\gamma},2L^{-\gamma})$. Each count in each such run exceeds a square by a positive $O(X^2/L^{1/2+\gamma})$. The same statement with the arc reflected gives runs lying on the lower side of squares.

First, the rectangle discrepancy of the smooth pair $(F(n),F(n+1)-F(n))$ is $O_A(L^{-A})$ for every fixed $A>0$. For frequencies $|k|,|j|\le H=\lfloor L^{A+1}\rfloor$ with $k\ne0$, differentiate the phase above three times. Its third derivative has fixed sign and magnitude comparable to $\lambda=|k|/(XL^{3/2})$. Indeed $F'''(y)\sim-1/(2y(\log y)^{3/2})$ and $F''''(y)=O(1/(y^2(\log y)^{3/2}))$, by the same differentiated logarithmic-integral expansion. Thus the term multiplied by $j$ is $o(\lambda)$ uniformly. The third derivative bound used earlier gives a normalized sum $O(\lambda^{1/6}+X^{-1/2}\lambda^{-1/6})=O(X^{-1/6}L^{O_A(1)})$. If $k=0$ and $j\ne0$, the second derivative test gives $O(X^{-1/2}L^{O_A(1)})$. The two-dimensional Erdős–Turán–Koksma inequality sums these bounds with total weight $O((\log(2H))^2)$ and adds $O(1/H)$. [Third derivative estimate](#a-power-saving-for-equal-inputs) · [Erdős–Turán–Koksma inequality](https://publi.math.unideb.hu/paper/1640/download/10_5486_PMD_2011_5092.pdf#page=2)

Choose $0<\kappa<1/2-3\gamma$ and put $\eta=L^{-\gamma-\kappa}$. Uniformly for $0\le j<r$ the difference between $F(n+j)$ and $F(n)+j(F(n+1)-F(n))$ is $O(r^2/\sqrt L)=o(\eta)$. By the earlier mean-square estimate, the proportion of starts having any $|s_{n+j}-F(n+j)|>\eta$ is $O(r/(L\eta^2))=o(\ell^2/r)$. For every shift, the sum is bounded by the same estimate over $[X,3X]$. Outside this exceptional set, the progression in the smooth pair with its arc contracted or expanded by $2\eta$ at each endpoint bounds the desired test from both sides.

For an arc of length $a=\ell+O(\eta)$ the allowed smooth pairs have area $a^2/(r-1)$ by the preceding real-step calculation. In the unit square the region is a bounded number of polygons of uniformly bounded perimeter. Translating the first coordinate and splitting at the wrap of the step coordinate preserve these bounds. Cover with a square grid of mesh comparable to $L^{-M}$. Boundary cells have total area $O(L^{-M})$ and the discrepancy cost of all grid cells is $O_A(L^{2M-A})$. Taking $M>3\gamma+1$ and $A>2M+3\gamma+1$ makes both errors $o(\ell^2/r)$. The contraction and expansion each change the area by $o(\ell^2/r)$. This proves the claimed asymptotic.

**The transition at $\gamma=1/6$.** For the same arc length $\ell=L^{-1/6}$ and $R=r-1\sim cL^{1/6}$ with a fixed $c>0$, the number of starts is
$$
\frac{X\ell^2}{R}\big(V(c^2/2)+o(1)\big),\qquad
V(A)=\operatorname{area}\{(\alpha,\beta)\in[0,1]^2:\sqrt\alpha+\sqrt\beta\ge\sqrt A\}.
$$
In particular, for $r=\lfloor L^{1/6}\rfloor$ the leading constant in front of $X/\sqrt L$ is $23/24$. For any fixed $\gamma>1/6$, returning to $r=\lfloor L^\gamma\rfloor$ and $\ell=L^{-\gamma}$, at most $O_\gamma(L^{3+3\gamma})$ starts on the block have every fractional part in a single prescribed arc of length $\ell$.

At the transition use the explicit-formula center $f=\sqrt{C_T}$ from the earlier proof with $T=X^{1/4}$. The normalized sampled mean square of $s_n-f(n)$ is $O(X^{-1/4}L)$ on the enlarged block. This follows by using this $T$ in the displayed bound for $R_T(n^4)/n^2$ and in the partial-summation error before the choice $T=\sqrt X$. The derivative argument there applies through order four: after the first derivative, each of the next three costs at most a factor $1+T$. The normalized center perturbation $e^{-4u}(C_T(e^u)-\operatorname{li}(e^{4u}))$ and its first four derivatives are $O(X^{-2}(1+T)^4\log(2T))=O(X^{-1}L)$. Taking square roots incurs a factor polynomial in $L$ through these four derivatives. Consequently $f''(y)=L^{-1/2}+O(L^{-3/2})$, $f'''(y)\sim-1/(2y(\log y)^{3/2})$ and $f''''(y)\ll1/(y^2L^{3/2})$ uniformly on the block enlarged to $3X$. The same frequency estimates give rectangle discrepancy $O_A(L^{-A})$ for $(f(n),f(n+1)-f(n))$. [Sampled remainder and differentiated center](#a-power-saving-for-equal-inputs)

Put $t=L^{-1/2}$. Summing second differences, each equal to $t+O(L^{-3/2})$ by integration of $f''$, gives
$$
f(n+j)=f(n)+j(f(n+1)-f(n))+t\,j(j-1)/2+O(R^2L^{-3/2}).
$$
The error is $O(\ell/L)$. Outside a proportion $O(rX^{-1/4}L/(\ell/\sqrt L)^2)=o(\ell^2/R)$ of starts, all $r$ sampled errors $|s_{n+j}-f(n+j)|$ are at most $\ell/\sqrt L$. It suffices to count the quadratic model with arc length $a=\ell+O(\ell/\sqrt L)$, using both the contracted and enlarged arc as before.

Translate the arc to $[0,a]$. Consecutive real differences of lifted values in this interval lie in $[-a,a]$, and their successive changes equal $t$ modulo one. Since $2a+t<1$, those changes equal $t$ as real numbers. Thus the lifts are $u+jd+t\,j(j-1)/2$, with $d$ the unique step representative in $[-a,a]$. The allowed $(u,d)$ form a convex polygon in a bounded box, cut into at most a bounded number of pieces by the torus coordinates. Its boundary meets $O(1/\delta)$ cells in a grid of mesh $\delta$, uniformly in $r$, by splitting the convex boundary into coordinate-monotone arcs. The rectangle discrepancy and grid argument above therefore give its area up to $o(\ell^2/R)$.

Write $u=a\alpha$ and let $a\beta$ be the final lifted value. At $j/R=z$ the intermediate value is
$$
a((1-z)\alpha+z\beta)-tR^2z(1-z)/2 .
$$
For $\alpha,\beta\in[0,1]$ the upper constraint holds throughout. The lower constraint at the grid points $0<z<1$ requires $\alpha/z+\beta/(1-z)\ge tR^2/(2a)$. The infimum over $0<z<1$ is $(\sqrt\alpha+\sqrt\beta)^2$, by Cauchy–Schwarz with equality at the minimizing ratio, or by taking an endpoint limit. The grid becomes dense and $tR^2/(2a)\to c^2/2$. Off the zero-area equality curve, the indicators converge to the indicator defining $V(c^2/2)$. The change from $(u,d)$ to the two scaled endpoints contributes the factor $a^2/R$ in area. Bounded convergence now gives the claimed formula for either arc. For $0\le A\le1$, substituting $(\sqrt\alpha,\sqrt\beta)=(p,q)$ gives excluded area $\int_{p+q<\sqrt A}4pq\,dp\,dq=A^2/6$ in the positive quadrant. At $A=1/2$ this gives $V=23/24$.

There is also a finite check on the leading constant. For $0<A\le1$, the forbidden region at a mesh point $z_j=j/R$ is the triangle below the line with intercepts $(Az_j,0)$ and $(0,A(1-z_j))$. The upper boundary of their union switches from line $j$ to line $j+1$ at $(Az_jz_{j+1},A(1-z_j)(1-z_{j+1}))$. This follows by equating their heights. Their slopes increase with $j$ and the intersections increase in the first coordinate, so every interior line appears in this order. The endpoint knots at $j=0,R-1$ lie on the axes. Summing the trapezoid areas gives
$$
\frac{2A^2}{R^4}\sum_{j=1}^{R-1}j(R-j)^2
=\frac{A^2}{6}(1-R^{-2}).
$$
At $A=1/2$ the allowed area is exactly $23/24+1/(24R^2)$. Lean checks the finite sum identity for every positive $R$. [Finite area calculation](ShiftedRoots.lean)


For $\gamma>1/6$ use instead the center with $T=X/L^2$, whose total squared sample error is $O(L^3)$ and whose positive curvature is $\asymp L^{-1/2}$ as in the nearby-triples proof. There are $O(L^3/\ell^2)$ individual inputs where the error exceeds $\ell$. On a run avoiding these inputs, choose integers $m_j$ so that every $f(n+j)-m_j$ lies in one real interval of length $3\ell$. The integer second differences of $m_j$ have modulus $O(L^{-1/2}+\ell)<1$, so $m_j$ is affine in $j$. For $k=\lfloor R/2\rfloor$, the centered second difference $f(n+2k)-2f(n+k)+f(n)$ is at least a constant times $k^2/\sqrt L$ by two integrations. The same difference of the residuals is at most $6\ell$. Since $R^2/(\sqrt L\,\ell)\to\infty$, every such run contains an exceptional input. Each exceptional input belongs to at most $r$ runs. This gives the stated polylogarithmic bound. [Total squared error and curvature](#nearby-triples-of-square-hits)

### Nearby triples of square hits

There is a constant $c>0$ such that, on every sufficiently large block $X<n\le2X$, at most $O((\log X)^4)$ triples of distinct square hits have first and last inputs within $c(\log X)^{1/6}$ of each other. In particular at most $O((\log X)^5)$ positive starting inputs $n\le X$ give three consecutive square hits. The statement allows an individual hit at any sufficiently large input.

Put $L=\log X$. Use the same explicit-formula center $f_T(y)=\sqrt{C_T(y)}$ as above with $T=X/L^2$. The discrete estimate before the substitution $T=\sqrt X$ gives a root mean square of $O(\log(2T)/\sqrt T+L^2/\sqrt X)=O(L^2/\sqrt X)$ for $R_T(n^4)/n^2$. Passing to $s_n=\sqrt{\pi(n^4)}$ divides this term by a factor $\gg\sqrt L$. The remaining partial-summation terms after division are $O(\log(2T)/(T L^{3/2})+X^{-2/3}L^{5/2})$, and the square denominator is $\gg X^2/\sqrt L$. Hence

$$
\sum_{X<n\le2X}|s_n-f_T(n)|^2\ll L^3.
$$

Only two derivatives of the center are needed. For $u=\log y$ the earlier differentiation argument, now truncated after derivative two, bounds $e^{-4u}(C_T(e^u)-\operatorname{li}(e^{4u}))$ and its first two derivatives by $O(X^{-2}(1+T)^2\log(2T))=O(L^{-3})$. With $B(u)=e^{-4u}\operatorname{li}(e^{4u})\asymp1/L$, taking square roots changes $\sqrt B$ and its first two derivatives by $O(L^{-5/2})$. This follows by differentiating the square root and using $B'=O(L^{-2})$, $B''=O(L^{-3})$. Writing $f_T(y)=y^2 g_T(\log y)$ now gives $f_T''(y)=2g_T+3g_T'+g_T''\asymp L^{-1/2}$ with positive sign throughout the block. [Explicit-formula and derivative estimates](#a-power-saving-for-equal-inputs)

For gaps $a,b\ge1$ write $u,v=u+a,w=u+a+b$. If all three are square hits, $bs_u-(a+b)s_v+as_w$ is an integer. The same expression formed with $f_T$ equals $ab(a+b)f_T''(\xi)/2$ for some $u<\xi<w$, by the second divided-difference formula. If $a+b\le cL^{1/6}$, choosing $c$ small makes this expression lie between $c_1 ab(a+b)/\sqrt L$ and $1/2$. Its distance to an integer is therefore at least the lower bound. At least one of the three approximation errors has magnitude $\ge c_1 ab/(2\sqrt L)$. The sum-of-squares estimate allows only $O(L^4/(a^2b^2))$ such exceptional inputs. For fixed gaps any single input belongs to at most three triples. Summing over the gaps costs a bounded factor because $\sum_{a,b\ge1}a^{-2}b^{-2}<\infty$. This proves the block bound. For consecutive inputs, summing over dyadic blocks and adding at most two crossing triples per boundary gives the claimed cumulative estimate. Lean verifies the integer-distance step for arbitrary nonnegative integer gaps and any three approximating real values. [Finite transfer theorem](SquareError.lean)

### Separation of square-indexed prime gaps

Write $q_j$ for the $j$th prime, starting with $q_1=2$. A diagonal quartic solution with positive root $m$ is equivalent to a fourth power in $[q_{m^2},q_{m^2+1})$. For every fixed real $0\le g<1/2$, there is a threshold such that, if two square indices $m^2<n^2$ beyond it both have this property, then

$$
n-m>m^g .
$$

For $g=1/3$, a hit at a sufficiently large root $m$ excludes the next $\lfloor\sqrt[3]{m}\rfloor$ integer roots on the diagonal. The threshold is existential. [Exact gap equivalence and spacing proof](QuarticSearch.lean)

The analytic input is Guth and Maynard's Corollary 1.3. For $X^{3/4}\le H\le X^{7/8}$ it implies $\pi(X+H)-\pi(X)\ge H/(2\log X)$ uniformly for sufficiently large $X$. Their lower endpoint is $X^{17/30+\varepsilon}$ and their upper endpoint is $X^{0.99}$. One may take $\varepsilon=1/30$. The error divided by the main term tends to zero. Lean states this half-main-term bound explicitly as a premise and proves its specialization and the spacing conclusion. The output-root counting and block theorems above are proved directly from Mathlib. [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2) · [Published paper](https://annals.math.princeton.edu/2026/203-2/p06)

Indeed, put $F(x)=\pi(x^4)$ and $H=(x+1)^4-x^4$. The bound at $X=x^4$ gives $F(x+1)-F(x)\ge x^3/(2\log x)$ eventually. If $F(x)=m^2$ and a later input gives $n^2$, with $n-m\le m^g$, then $F(x+1)-F(x)\le (n-m)(n+m)\le3m^{1+g}$. Since $m\le2x^2$, this is at most $12x^{2+2g}$. For $g<1/2$, the prime-count lower bound eventually exceeds that quantity. The contradiction proves separation.

The scale can also be read from the full short-interval asymptotic. It gives $F(x+1)-F(x)\sim x^3/\log x$. The prime number theorem gives $F(x)\sim x^4/(4\log x)$, and the same equivalent holds for $F(x+1)$. Dividing the increment by $\sqrt{F(x+1)}+\sqrt{F(x)}$ shows that $\sqrt{F(x+1)}-\sqrt{F(x)}\sim x/\sqrt{\log x}$. Taking integer parts changes the difference by less than one. This last asymptotic is a written deduction. The formal spacing theorem gives the displayed power bound for square hits. The existence of even a single diagonal hit is still open. [Short-interval asymptotic](https://arxiv.org/pdf/2405.20552#page=2) · [Prime-count estimates of Rosser and Schoenfeld](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)
