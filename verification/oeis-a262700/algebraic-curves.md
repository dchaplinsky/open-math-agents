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

Run the Lean files from the pinned formal-conjectures checkout with `evidence_dir` set to this evidence directory. The integer-relation theorem uses only Mathlib and the elementary estimates in `PrimeRatio.lean`.

~~~sh
curve_build=$(mktemp -d)
lake env lean -DwarningAsError=true -R "$evidence_dir" -o "$curve_build/PrimeRatio.olean" "$evidence_dir/PrimeRatio.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true "$2/AlgebraicCurves.lean"' _ "$curve_build" "$evidence_dir"
~~~
