# Square roots close to a given straight line

Write $C_x=\pi(x^4)$ for $x\ge2$. For **any real slope $r$**, at most one input with $C_x=m^2$ can satisfy $|m-rx|\le1{,}800$. The same conclusion holds for the widening interval $|m-rx|\le9x/(20\sqrt{4\log(x+1)})$ at inputs beyond the verified prefix. Given a positive rational slope, the algorithm recovers the only possible input, or proves that there is none. One exact prime count at a recovered input decides every allowed integer offset at once. [Inverse algorithm](affine_inverse.py) · [Lean deductions](AffineSlopes.lean) · [Verified prefix](power-windows.md)

For $r=5{,}125$ the only possible input is $32{,}634$. Its prime count is $27{,}972{,}321{,}007{,}745{,}283\equiv3\pmod4$. Every square is zero or one modulo four. Thus all 3,601 integral offsets $-1{,}800\le b\le1{,}800$ in $m=5{,}125x+b$ are excluded at every input. [Measurement](affine-certificate.json) · [Single-input test](affine_inverse.py)

There are 1,680,000,001 integers $d$ between $-840{,}000{,}000$ and $840{,}000{,}000$. For **1,679,999,975** of them, the equations
$$C_x=m^2,\qquad 2m=2{,}095{,}508{,}659x+d$$
are impossible at every integer $x\ge2$. The remaining 26 offsets can occur only at $x=10^{10}$. Whether any occurs there remains open. [Integer offsets and prime-count test](affine_windows.py) · [The interval at ten billion](ten-billion-powers.md)

## Recovering the only possible input

Put $v_x=4\log x$, $B(v)=e^{-v}\operatorname{Ei}(v)$, $G(x)=x\sqrt{B(v_x)}$ and $z_x=\sqrt{C_x}/x$. Thus $G(x)=\sqrt{\operatorname{li}(x^4)}/x$. For $v\ge40$ one has $1/v<B(v)<21/(20v)$. At 40 both inequalities follow by interval arithmetic. The derivatives of $\operatorname{Ei}(v)-e^v/v$ and $(21/20)e^v/v-\operatorname{Ei}(v)$ are positive thereafter. Since $B'=1/v-B$,
$$G'(x)=\frac{2/v_x-B(v_x)}{\sqrt{B(v_x)}}>\frac{0.92}{\sqrt{v_x}}.$$
Schoenfeld's bound at $x^4$ and the identity for the difference of two square roots give
$$|z_x-G(x)|\le \frac{v_x^{3/2}}{8\pi x}+\frac{2\sqrt{v_x}}{x^3}.$$
The extra two units in the prime-count error cover both logarithmic-integral conventions. The estimate uses the classical Riemann hypothesis. [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Constants at the endpoints](affine_inverse.py)

Take $X_0=26{,}281$ and $V=4\log(x+1)$. Across $x\ge X_0$, the functions $V^2/x$ and $V/x^3$ decrease and $V^2/(8\pi x)+2V/x^3<0.003$ at the first input. Also $4\log(X_0-1)>40$. If $|z_x-r|\le0.45/\sqrt V$, then $|G(x)-r|<0.453/\sqrt V$. On $[x-0.493,x+0.493]$ the derivative exceeds $0.92/\sqrt V$. The product $0.493\cdot0.92$ exceeds $0.453$. Hence
$$G(x-0.493)<r<G(x+0.493).$$
The unique real crossing $Y$ with $G(Y)=r$ therefore satisfies $|x-Y|<0.493$. It is enough to enclose $Y$ to width $4/1024$ because $2(0.493)+4/1024<1$. The inverse algorithm uses strict comparisons at two interior points, so an exact tie at one test point does not prevent refinement. Any eligible crossing is above $X_0-1$, even when a small supplied slope has no such crossing. Finally $1{,}800\sqrt V/x<0.45$ at $X_0$ and this ratio decreases. The earlier finite check excludes all $x<X_0$. Lean checks the passage from the derivative and error inequalities to both strict comparisons and the uniqueness of the recovered input. [Program](affine_inverse.py) · [Uniqueness for the rounded interval](AffineSlopes.lean)

## The slope that recovers ten billion

For $a=2{,}095{,}508{,}659$ the real crossing lies strictly between $10^{10}+418/1024$ and $10^{10}+419/1024$. The inverse with $r=a/2$ returns $10^{10}$. The widening bound is sufficient to capture **every** $x\ge9\cdot10^9$ with $|2m-ax|\le840{,}000{,}000$. At the left endpoint $0.45x/\sqrt V>422{,}973{,}417$ and this function increases. For $2\le x\le10^8$ use $m\le x^2$ at a hit, giving $ax-2m\ge x(a-2\cdot10^8)>840{,}000{,}000$. For $10^8<x<9\cdot10^9$ use the proved increase of $z_x$ and the upper prime-count bound at $9\cdot10^9$, which gives $z_x<946{,}000{,}000$. Then $ax-2m>(a-2\cdot946{,}000{,}000)x>840{,}000{,}000$. [Monotonicity](prime-ratio.md#growth-between-two-fourth-powers) · [Numerical comparisons](affine_windows.py)

These comparisons also hold with $m$ replaced by the real $s_x=\sqrt{C_x}$, since they use only $s_x\le x^2$, monotonicity and the inverse bound. At $10^{10}$ the refined prime-count interval gives
$$418{,}569{,}204.230470<(a/2)10^{10}-s_{10^{10}}<418{,}569{,}230.904792.$$
Every other input has $|s_x-(a/2)x|>420{,}000{,}000$. Thus $10^{10}$ is the unique minimizer over all integer $x\ge2$, regardless of whether its prime count is square. [Certified minimum](affine_windows.py) · [Count interval](ten-billion-powers.json)

At $x=10^{10}$ the certified square-root interval gives exactly the 26 signed offsets $-837{,}138{,}460,-837{,}138{,}458,\ldots,-837{,}138{,}410$. This proves the claimed all-input exclusion. It also proves $|m-(a/2)x|>(2/5)x/\sqrt V$ at **every** possible square hit. Indeed any hit inside this smaller interval would be recovered by the inverse, and even the closest of the 26 offsets at that input violates the smaller inequality. [Prime-count certificate](ten-billion-powers.json) · [Formal conversion to offsets](AffineSlopes.lean) · [Width comparison](affine_windows.py)

## An exhaustive search in small numerators and offsets

For the joint conditions $C_x=m^2$, $1\le p\le50{,}000$, $q\ge1$ and $|qm-px|\le32$, two exhaustive enumerations give 2,473 candidate tuples $(p,q,x,m)$ with $p/q$ in lowest terms, at 285 inputs. The signed prime-count windows and previous refined bounds leave 932 tuples. Exact counts and modular checks leave 872 tuples at 219 inputs. The first possible numerator in each narrower range gives the following proven exclusions for every integer input and every positive denominator. Dividing $p,q$ by their greatest common divisor can only decrease the numerator and absolute error. [Initial tuples](affine-candidates.csv) · [Measurements and survivors](affine-certificate.json)

| Largest allowed value of $\lvert qm-px\rvert$ | Every positive numerator through this bound is excluded |
| ---: | ---: |
| 0 | 25,167 |
| 1 | 20,749 |
| 2 | 14,941 |
| 4 | 14,941 |
| 8 | 11,637 |
| 16 | 8,845 |
| 32 | 8,771 |

To prove the finite search region, the verified prefix allows $x\ge26{,}281$, so $qm\le px+32\le(p+1)x$. Chebyshev's bound $x^4<8C_x\log x$ yields $(qx)^2<8(p+1)^2\log x$. For $x\ge B=2^{20}$, $\log x=\log B+\log(x/B)<14x/B$ and $112(50{,}001)^2<B^2$, giving $x^2<Bx$. Thus $x<B$ and $qx<11(p+1)$. Lean proves the triangle directly for every nonnegative allowed error at most $x$. [Chebyshev inequality and finite proof](AffineSlopes.lean)

One enumeration scans each $x$ with block Taylor bounds, tests possible denominators and intersects with the pointwise intervals. The other scans each $q$ and each $x$ in its allowed range, tests every square root allowed by the independent prime-count enclosure, and takes the nearest numerator. It is the only one possible since $x>2\cdot32$. The full tuple lists agree. For all 285 slopes the certified inverse separately recovers the same input. The further prime-count intervals combine 2,024 independently checked lower-argument counts with the signed zero sums through height 44 million. Only the finite zero verification is needed for these 285 intervals. The tag in each zero-sum row is the smallest candidate root squared at that input. Its interval applies to every root there. [Search implementations](affine_roots.py) · [Window verifier](affine_windows.py) · [Finite-height estimates and raw data](powerful-roots.md#the-prime-counts-at-the-remaining-pairs)

## How far most integer slopes miss

Let $s_x=\sqrt{\pi(x^4)}$ and $D(r)=\min_{x\ge2}|s_x-rx|$ over integer $x$. The minimum exists since $s_x/x$ tends to infinity. For every $0\le\alpha\le1/2$ and every fixed $0\le\theta\le1$, the proportion of integers $K<k\le2K$ for which $D(k+\theta)>\alpha(k+\theta)$ tends to $1-2\alpha$. The convergence is uniform in $\theta$. In particular, even allowing **every** integer intercept $|b|\le K^\gamma$ with any fixed $0\le\gamma<1$, the proportion of integer slopes in the block for which $\pi(x^4)=(kx+b)^2$ is possible at any input tends to zero.

Here are the estimates. Let $Y(r)$ be the large real inverse of $G$. On writing $v=4\log y$, integration by parts gives $B(v)=v^{-1}+v^{-2}+2v^{-3}+O(v^{-4})$. Its differential equation supplies the derivative expansions. Consequently $G(y)\sim y/\sqrt v$, $G'(y)=v^{-1/2}(1+O(1/v))$ and $G''(y)\sim-2/(yv^{3/2})$. Hence $Y(r)\sim r\sqrt{4\log r}$ and $Y''(r)=-G''(Y(r))/G'(Y(r))^3\sim2/Y(r)$. [Prime-count and derivative estimates](prime-ratio.md) · [Integral conventions and arithmetic checks](affine_inverse.py)

Put $y=Y(r)$, $L=\log r$ and let $\|y\|$ denote distance to the nearest integer. There is an absolute constant $C$ such that
$$(1-C/L)r\|y\|-CL^{3/2}\ \le D(r)\le\ (1+C/L)r\|y\|+CL^{3/2}.$$
At the nearest integer $x$ one has $s_x-rx=x(G(x)-r)+O(L^{3/2})$ and $xG'(\xi)=r(1+O(1/L))$ between $x$ and $y$. This proves the upper bound. In particular $D(r)<0.6r$ eventually. If $x\le y/2$, monotonicity of $z_x$ gives $z_x\le(1/2+o(1))r$, and $x\ge2$ excludes such a minimizer. If $x\ge2y$, monotonicity gives $z_x\ge(2+o(1))r$. For $y/2<x<2y$ with residual at most $0.6r$ one has $|G(x)-r|\ll r/x+L^{3/2}/x\ll L^{-1/2}$. The lower derivative bound throughout this interval gives $|x-y|=O(1)$. Now the same mean-value estimate proves the lower bound.

For $K<k\le2K$ the second derivative of $Y(k+\theta)$ is comparable to $\lambda=1/(K\sqrt{\log K})$, with absolute constants. At frequency $h$ the second-derivative test gives $O(K\sqrt{h\lambda}+(h\lambda)^{-1/2})$ for its exponential sum. Erdős–Turán with a cutoff of order $\lambda^{-1/3}$ gives an absolute counting error of $O(K\lambda^{1/3}+\lambda^{-1/2})=O(K^{2/3}(\log K)^{-1/6})$ for any arc modulo one. Thus $\|Y(k+\theta)\|$ has limiting distribution function $2t$ on $[0,1/2]$. The estimate for $D$ proves the claimed distribution. More quantitatively, for $0\le B\le K/2$ the number of slopes in the block admitting **any** input with $|s_x-(k+\theta)x|\le B$ is
$$O\!\left(B+K^{2/3}(\log K)^{-1/6}\right).$$
Indeed their inverse distances are $O((B+(\log K)^{3/2})/K)$, with the trivial bound sufficient if this width is large. This upper bound applies to square hits throughout the corresponding affine bands. [Van der Corput second-derivative test, §3.1](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán inequality, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

## Reproduction

~~~sh
python3 affine_inverse.py 2095508659 2
python3 affine_roots.py
python3 affine_roots.py --independent
python3 affine_windows.py
python3 affine_windows.py --independent
lake env lean -DwarningAsError=true AffineSlopes.lean
~~~

For the Lean command, compile PrimeRatio.lean in the same Mathlib environment and put its compiled module on the search path. The Python programs use python-flint. For raw replay, pass the Odlyzko table using the zero-table option, the five regenerated bracket directories using the bands option and the compiled grid program using the library option. Primecount and parity executables can also be supplied to reproduce the measurements. [Raw certificate construction](grid-bound.md#reproduction) · [Exact prime-count parity](prime-parity.md)
