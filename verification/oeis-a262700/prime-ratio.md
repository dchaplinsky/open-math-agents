# Rational ratios at quartic square hits

Put $C_x=\pi(x^4)$, $U_x=C_x/x^4$, and $R_x=x^2/\sqrt{C_x}$ for integers $x\ge2$.
The sequence $U_x$ is strictly decreasing. Consequently each positive rational number occurs at most once as $R_x$.
If $C_x=m^2$ and $x^2/m=a/b$ in lowest terms, then

$$ a>512. $$

This last exclusion holds for every $x$ and $m$. For example, $x^2=7m$ is impossible whenever $C_x=m^2$. The written proof uses Schoenfeld's estimate under RH and the published verification of RH. A Lean lemma proves the arithmetic deduction from monotonicity and two strict comparisons. The endpoint comparisons use Arb interval arithmetic. [Schoenfeld, Corollary 1, (6.18)](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Lean deduction](PrimeRatio.lean) · [Computation](prime_ratio.py)

The following estimates have proofs entirely in Lean from Mathlib. First, every hypothetical hit satisfies $2m<x^2$. Sieve by $2,3,5,7$. At most 48 integers in each complete block of 210 are coprime to 210, and $\pi(210)=46$. Mathlib's corresponding interval bound gives $4\pi(N)<N$ for $N\ge2401=7^4$. At each $x=2,\ldots,6$ a kernel-checked count rules out a square. Second, if $A$ is a natural number and $x^2\le Am$ at a hit, then $x<3^{A^2}$. Indeed Chebyshev's explicit bound gives $C_x\log x\le(\log2)x^4+x^2\log x<x^4$ using $4\log x\le x^2$ for $x\ge2$ and $\log2<3/4$. Thus $\log x<A^2$. The complementary lower estimate $x^4<8C_x\log x$ follows from Chebyshev's bound $C_x\log(x^4)\ge x^4\log 2-\log(x^4+1)$. For $x\ge3$ use $\log(x^4+1)<4x\le4x^4/27$ and $\log2-4/27>1/2$. The remaining input is checked directly. Thus every hit has $m^2\log x<x^4<8m^2\log x$, with both strict inequalities checked in Lean. At any prescribed integer $A$, both $x^2/m\le A$ and $m/x\le A$ give finite decision regions. For the latter, $x^4<8m^2\log x\le8A^2x^3$ gives $x<8A^2$. [Elementary sieve proof](LocalPrimePowers.lean) · [Formal logarithmic bound and integer cutoff](PrimeRatio.lean)

## Strict decrease at every integer

Let $v_x=4\log x$ and $B(v)=e^{-v}\operatorname{Ei}(v)$, so $B(v_x)=\operatorname{li}(x^4)/x^4$. For $x^4\ge2657$ Schoenfeld gives

$$ |U_x-B(v_x)|<\frac{v_x}{8\pi x^2}. $$

The function $\operatorname{Ei}(v)-e^v(1/v+1/v^2)$ is positive at $v=10$ and its derivative is $2e^v/v^3>0$. Hence $-B'(v)=B(v)-1/v>1/v^2$ for $v\ge10$. Using $\log(1+1/x)\ge 1/(x+1)$ gives

$$ B(v_x)-B(v_{x+1})>\frac{4}{(x+1)v_{x+1}^2}. $$

The sum of the two error bounds is at most $v_{x+1}/(4\pi x^2)$. The main difference exceeds this sum for all $x\ge256$. Indeed, $v_{257}^3\,257/(16\pi\,256^2)<0.854$. The factor $(x+1)\log^3(x+1)/x^2$ decreases thereafter because its logarithmic derivative is $(1+3/\log(x+1))/(x+1)-2/x<0$. These inequalities prove $U_x>U_{x+1}$ from $x=256$ onwards.

For $2\le x\le7$ an Eratosthenes sieve counts both endpoints. For $8\le x\le255$, Büthe's finite-range intervals have lower endpoint at $x$, divided by $x^4$, strictly above their upper endpoint at $x+1$, divided by $(x+1)^4$. Recorded exact counts through $256$ give a second check. The program also certifies the two numerical premises at $v=10$ and $x=256$. [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2) · [Exact counts](prefix.csv) · [Verifier](prime_ratio.py)

## Growth between two fourth powers

In the other direction, $C_x/x^3$ strictly increases for every integer $x\ge2$. The smooth center for this ratio is $F(x)=xB(4\log x)$. Its derivative is $4/v-3B(v)>2/(5v)$ for $v=4\log x\ge10$, using $B(v)<6/(5v)$ proved below. Its increase from $x$ to $x+1$ exceeds $2/(5v_{x+1})$. The two error bounds for the cubic ratios sum to at most $v_{x+1}/(4\pi x)$. For $x\ge256$ the first quantity is larger, since $5v_{257}^2/(8\pi\,256)<0.383$ and $\log^2(x+1)/x$ decreases there. Through $x=255$, the earlier exact counts and the directed finite intervals both verify the strict increases. [Endpoint checks](prime_ratio.py)

In particular, at any square hit one has $3528x<m$, $565x^3<m^2$, and $6m<x^2$. The first two inequalities follow by increasing $C_x/x^2$ and $C_x/x^3$ from $x=22{,}030$. The lower bound there exceeds both $(3528x)^2$ and $565x^3$, and every smaller input misses. The last inequality follows by decreasing $C_x/x^4$ from $22{,}002$ as below. Every fixed positive ratio $m/x$ can occur at most once. More generally, if $x<y$ both give hits with roots $m,n$, then $(y/x)^{3/2}<n/m<(y/x)^2$. [Finite proof and ledger](polynomial-inputs.md#finite-exclusions)

## Excluding all inputs at a specified ratio

Suppose $a,b$ are coprime positive integers. A hit with $x^2/m=a/b$ requires $a^2U_x=b^2$ and $a\mid x^2$. For $a=\prod p^{e_p}$ put $s=\prod p^{\lceil e_p/2\rceil}$. The second condition is equivalent to $s\mid x$. If a positive multiple $u$ of $s$ satisfies

$$ a^2U_u>b^2>a^2U_{u+s}, $$

every permissible input is excluded. Each lies on or below the first endpoint or on or above the second. For $a=7,b=1$, the two endpoints are $269{,}766$ and $269{,}773$. For $a=10,b=1$ they are $92{,}692{,}355{,}440$ and $92{,}692{,}355{,}450$. [Lean proof](PrimeRatio.lean) · [Endpoint generator and checks](prime_ratio.py)

The previously verified input prefix ends at $P=22{,}002$. Its upper prime-count bound is $M=6{,}013{,}615{,}033{,}643{,}361$, with $36M<P^4$. Ratios satisfying $a^2M\le b^2P^4$ cannot occur after $P$ by strict decrease and cannot occur at or before $P$ by the prefix check. This covers all $b>a/6$. For $1\le a\le512$, the remaining coprime pairs give 12,789 strict brackets and no exceptions. The lower endpoint for $512/1$ has 28,463 decimal digits. The comparisons use $\operatorname{li}(u^4)/u^4$ and Schoenfeld's error at each endpoint. [Prefix exclusion](README.md#square-counts-through-input-22002) · [Certificate](prime-ratio-certificate.json)

Run both commands below in the evidence directory with python-flint 0.9.0. The first run locates endpoints using Newton iteration in $v$, and the second uses Newton iteration in $x$ at greater precision. Both verify strict signs from directed enclosures. Convergence of the proposed Newton iterates is unnecessary for the proof. The digest includes the exact lower endpoint and the pair $(a,b)$ in lexicographic order. [Program](prime_ratio.py)

~~~sh
python3 prime_ratio.py
python3 prime_ratio.py --independent
~~~

## Distance from a multiple and separation of possible hits

For a possible hit beyond the prefix, let $X$ be the large real solution of $B(4\log X)=(b/a)^2$. It exists uniquely on $[x-1,x+1]$. Indeed, the lower bounds for the decrease of $B$ on either side of $x$ exceed the single Schoenfeld error at $x$ by the preceding estimates. The derivative gives the explicit necessary condition

$$
|x-X|<\frac{2(x+1)\log^2(x+1)\log x}{\pi x^2}
\le \frac{2(x+1)\log^3(x+1)}{\pi x^2}<\frac1{32}
\qquad (x\ge22{,}003).
$$

The final inequality holds at $22{,}003$ and the upper bound decreases thereafter. Thus the nearest integer to the smooth crossing must be a multiple of $s$. For unrestricted $a,b$ the argument leaves open whether a crossing can land close enough.

At any square hit write the ratio as $a/b$ in lowest terms. The number of hits at $x\le X$ with $b\le D$ is $O(D^2\sqrt{\log(2X)})$ for $D\ge1$. Indeed the prime number theorem gives $R_X\sim 2\sqrt{\log X}$, strict monotonicity makes each reduced fraction occur at most once, and there are at most $\sum_{b\le D}\lfloor bR_X\rfloor$ candidate fractions.

There is a local bound too. Write $G(v)=B(v)^{-1/2}$, so $G'(v)\sim1/(2\sqrt v)$ by $B(v)=1/v+1/v^2+O(v^{-3})$. Schoenfeld gives $R_x=G(v_x)+O(v_x^{5/2}/x^2)$ by the mean value theorem. Consequently $R_{x+1}-R_x\sim1/(x\sqrt{\log x})$. For two hits $x<y\le2x$ with respective reduced denominators $b,d$, rational separation and summation of the consecutive increments give

$$ bd\gg\frac{x\sqrt{\log x}}{y-x}. $$

For any fixed $D$ and $c>1$, sufficiently large intervals $[X,cX]$ thus contain at most one hit with denominator at most $D$. This follows also by observing $R_{\lfloor cX\rfloor}-R_{\lceil X\rceil}=O_c(1/\sqrt{\log X})$, whereas two different fractions with such denominators differ by at least $1/D^2$.

## What the pointwise prime-count bound leaves open

At **every** integer $x\ge8$, the open Schoenfeld interval for $\pi(x^4)$ contains a square. Thus applying this bound to one input at a time always leaves a candidate throughout its valid range. The two comparisons on a fixed rational ratio use the same estimate to exclude infinitely many potential pairs.

Write $t=x^4$, $v=\log t$, $A=\operatorname{li}(t)$ and $E=\sqrt t\,v/(8\pi)$. For $v\ge10$ one has $1/v<B(v)<6/(5v)$. The lower bound was proved above. For the upper bound, $6e^v/(5v)-\operatorname{Ei}(v)$ is positive at $10$ and has derivative $e^v(v-6)/(5v^2)>0$. Also $A>E$ because $v^2<8\pi x^2$, which follows from $\log x<x$ and $16<8\pi$. Concavity of the square root now gives

$$
\sqrt{A+E}-\sqrt{A-E}
=\frac{2E}{\sqrt{A+E}+\sqrt{A-E}}
\ge \frac E{\sqrt A}
>\frac{v^{3/2}}{8\pi\sqrt{6/5}}>1 .
$$

The last strict inequality already holds at $v=10$. This covers $x\ge13$. For $x=8,9,10,11,12$, directed ball arithmetic places the squares of $24,29,35,42,49$, respectively, strictly inside the five intervals. [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [Endpoint checks](prime_ratio.py)

The number of *distinct* roots $1\le m\le M$ whose square survives in at least one such open interval is asymptotic to

$$ \frac{2^{-5/4}}{\pi}\sqrt M\,(\log M)^{7/4}. $$

Indeed the interval in the root variable has width $(1+o(1))v^{3/2}/(8\pi)\sim(\log x)^{3/2}/\pi$, using $A\sim t/v$ and $E/A\to0$. Rounding its endpoints changes its integer count by $O(1)$. The centers $F(x)=\sqrt{\operatorname{li}(x^4)}$ have successive spacing asymptotic to $x/\sqrt{\log x}$ by differentiation. Since this dominates the widths, all sufficiently late intervals are disjoint and ordered. The inverse cutoff $F(X_M)=M$ satisfies $X_M\sim 2^{1/4}\sqrt M(\log M)^{1/4}$. At most one interval crossing the cutoff contributes an error of order $(\log M)^{3/2}$ in the total. Summing the widths up to $X_M$ gives $X_M(\log X_M)^{3/2}/\pi$ asymptotically, with a negligible $O(X_M)$ integer-rounding error. Determining which surviving squares are actual prime counts requires more information.
