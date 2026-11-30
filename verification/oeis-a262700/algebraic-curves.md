# A finite decision for every fixed algebraic relation

Let $F(X,M)$ be any nonzero polynomial with integer coefficients. Let $H$ be the sum of the absolute values of its coefficients after like terms have been collected, and let $d$ be its degree in $M$. Define

$$K=\max\{H+1,8(d+1)\}.$$

If $x\ge2$, $\pi(x^4)=m^2$, and $F(x,m)=0$, then **$x<3^{K^2}$**. The formula is independent of the degree in $X$. It also applies to a polynomial with rational coefficients after clearing its denominators. Thus the existence of a square prime count on any specified algebraic curve is decidable by a finite test. The bound can be far beyond practical computation. The Lean program takes a polynomial as a finite set of pairs of exponents with their nonzero integer coefficients. It proves the bound, the equivalence with a finite search and the correctness of a decision procedure. [Lean proof and decision procedure](AlgebraicCurves.lean) · [Elementary prime-count estimates](PrimeRatio.lean)

## Why the bound holds

At a hypothetical hit write $q=x^2/m$. The two elementary Chebyshev estimates give

$$\log x<q^2<8\log x.$$

Suppose $q>K$ and put $k=d+1$. Then $k\log q<kq\le q^2/8<\log x$, so $q^{d+1}<x$. Multiply the polynomial identity by $q^d$. For a term with exponents $(i,j)$, the resulting monomial is $x^{i+2j}q^{d-j}$. Choose a term with greatest weight $i+2j$, breaking ties by taking the smallest $j$. Denote its positive monomial by $V$. At equal weight every other monomial is at most $V/q$. At lower weight, even after multiplication by $q$, its power of $q$ is at most $q^{d+1}<x$, which is absorbed by one missing power of $x$. Its monomial is therefore also at most $V/q$. The sum of the absolute values of all other terms is at most $HV/q<V$. The distinguished term has absolute value at least $V$ because its coefficient is a nonzero integer. Cancellation is impossible. Thus $q\le K$, and the Chebyshev bound $\log x<q^2\le K^2$ gives $x<3^{K^2}$. The finite search tests the integer square root of the actual prime count at each eligible input. [Formal bounds at a hit](PrimeRatio.lean) · [Dominant term and finite equivalence](AlgebraicCurves.lean)

## An explicit family with no solutions

For every integer $b\le6{,}032{,}804{,}317{,}381{,}363$, the equations $m^2=x^3+b$ and $\pi(x^4)=m^2$ have no simultaneous solution with $x\ge2$. The same statement can be written as a single necessary inequality at every square hit, namely $m^2-x^3\ge6{,}032{,}804{,}317{,}381{,}364$.

All inputs below $22{,}030$ are covered by the finite exclusion. On each block in the table, monotonicity of prime counting bounds the count everywhere by the lower bound at the first input. Subtracting the cube of the last input still gives at least the claimed difference. The two implementations of Büthe's finite-range bound give the same three lower endpoints. [Finite exclusion and ledger](polynomial-inputs.md#finite-exclusions) · [Verifier](polynomial_inputs.py) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

| First input | Last input | Lower bound on the prime count |
| ---: | ---: | ---: |
| 22,030 | 22,030 | 6,043,495,936,808,364 |
| 22,031 | 22,249 | 6,044,565,151,968,045 |
| 22,250 | 32,767 | 6,282,135,348,863,584 |

For $x\ge32{,}768$ the inequality $\log(x/32{,}768)\le x/32{,}768-1$ gives $8\log x\le x/256$. Chebyshev's estimate $x^4<8\pi(x^4)\log x$ now gives $\pi(x^4)>256x^3$. Lean checks this entire tail from Mathlib, and checks the deduction for all inputs once given the three lower bounds and the finite prefix. [Proof of the tail and the finite deduction](AlgebraicCurves.lean)

## The count never equals a power of its input

For every integer $x\ge2$ and every integer $j\ge0$,

$$\pi(x^4)\ne x^j.$$

Consequently, a square root $m$ with $\pi(x^4)=m^2$ cannot equal $x^k$ for any integer $k\ge0$. This simultaneous exclusion for every exponent has a Lean kernel proof using Mathlib and the elementary sieve. [Proof](InputPowers.lean)

For $2\le x\le6$ direct prime counts give $x^2<\pi(x^4)<x^3$. For every $x\ge7$ the count lies strictly between $x^3$ and $x^4$. At the crossing, $\pi(6^4)=210<216$ and $\pi(7^4)=357>343$. For $7\le x\le31$, exact sieve inequalities at eleven inputs and monotonicity establish the lower bound. For $x\ge32$, the inequality $\log(x/32)\le x/32-1$ gives $8\log x\le x$. The elementary Chebyshev bound $x^4<8\pi(x^4)\log x$ then implies $x^3<\pi(x^4)$. Consecutive powers of $x$ contain no further power of $x$ between them. The proof checks the finite inequalities inside Lean. [Kernel-checked sieve](LocalPrimePowers.lean) · [Chebyshev estimate in Lean](PrimeRatio.lean)

## Inputs and square roots that share a base

Suppose $x=a^r$ and $m=a^s$, where $a\ge2$, $r\ge1$ and $s\ge0$ are integers. A solution of $\pi(x^4)=m^2$ would have to satisfy both

$$a^{2r-s}>1{,}000{,}000,\qquad r>18{,}000{,}000{,}000.$$

This excludes every choice of base and root exponent when $r$ is at most eighteen billion. For example, it excludes every power of ten as the root at $x=10^{10}$. Arbitrary roots at that input remain open. The quotient estimates below use unconditional bounds on the prime-counting function. [Two implementations](common_base.py) · [Results for arbitrary roots at ten billion](triangular-window.md)

Write $N=a^{4r}$, $d=2r-s$, $A=a^d$, $T=A^2$ and $L=\log N=4r\log a$. The strict inequality $\pi(N)<N$ forces $d\ge1$. At a hit $T=N/\pi(N)$. For $N\ge10^{12}$, Axler's reciprocal bounds give

$$L-1-\frac1L-\frac{3.69}{L^2}<T<L-1-\frac1L-\frac{2.85}{L^2}.$$

The denominators in Axler's bounds are positive throughout this range. The inequalities imply $T+1<L<T+2$, an interval of width one. Successive eligible exponents $r$ change $L$ by $4\log a>1$. Thus each representation $A=a^d$ leaves at most one possible exponent, regardless of its size. When $N<10^{12}$ the exact prefix excludes every input $x<1000$. [Axler, Corollary 3.3, fourth column](https://arxiv.org/pdf/1703.08032#page=6) · [Axler, Corollary 3.9, fourth column](https://arxiv.org/pdf/1703.08032#page=8) · [Exact prefix](prefix.csv)

For all $2\le A\le10^6$ there are 1,001,176 representations, including $d=1$. The first run enumerates powers directly and tests the first integer above $(T+1)/(4\log a)$ in the reciprocal bounds. The second factors $A$ and obtains the allowable $d$ from the greatest common divisor of its prime exponents. With $v=T+1$ and $w=T+2$ it checks the tighter necessary interval

$$v+\frac1w+\frac{2.85}{w^2}<4r\log a<v+\frac1v+\frac{3.69}{v^2}.$$

It uses integer comparisons after bounding $\log a$ in an interval of width $2^{-144}$. Both runs report zero surviving exponents. Their ordered $(A,a,d)$ records have SHA-256 `82396fed60f30e8ad5db248256a5e7c92436d674e6f3fa98d3942f5b5e243201`. Since $T<L$ and $a\le A$, a hit would give $r>A^2/(4\log A)$. The right side increases for $A\ge2$ and exceeds eighteen billion at $A=10^6$. [Reproducible verification](common_base.py)

The elementary Chebyshev bound also gives a finite range for the base at every fixed $r$. Since $a^{2s+2}\le a^{4r}<8a^{2s}r\log a$, division gives $a^2<8r\log a<8ra$, hence $a<8r$. Lean checks this deduction directly for the prime count. [Formal base bound](InputPowers.lean)

~~~sh
python3 common_base.py
python3 common_base.py --independent
~~~

Run the Lean files from the pinned formal-conjectures checkout with `evidence_dir` set to this evidence directory. The integer-relation theorem uses only Mathlib and the elementary estimates in `PrimeRatio.lean`.

~~~sh
curve_build=$(mktemp -d)
lake env lean -DwarningAsError=true -R "$evidence_dir" -o "$curve_build/PrimeRatio.olean" "$evidence_dir/PrimeRatio.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true "$2/AlgebraicCurves.lean"' _ "$curve_build" "$evidence_dir"
lake env lean -DwarningAsError=true -R "$evidence_dir" -o "$curve_build/LocalPrimePowers.olean" "$evidence_dir/LocalPrimePowers.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true "$2/InputPowers.lean"' _ "$curve_build" "$evidence_dir"
~~~
