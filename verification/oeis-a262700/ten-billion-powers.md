# Perfect-power tests at ten billion to the fourth

Let $P=\pi(10^{40})$. **If $P=b^k$ for integers $b,k\ge2$, then $k=2$ and $b$ is composite.** Thus $P$ cannot be a cube, a higher power or the square of a prime. The possibility that $P$ is the square of a composite integer remains open. The proof uses Schoenfeld's prime-count bound under the classical Riemann hypothesis. A separate calculation using only the verified finite zero height already excludes every $k\ge4$. [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [Verification of RH](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Kernel-checked integer deductions](TenBillionPowers.lean)

## The gap between two cubes

Write $t=10^{40}$, $q=\sqrt t=10^{20}$ and $L=\log t$. Schoenfeld bounds $|\pi(t)-\operatorname{li}(t)|$ by $qL/(8\pi)$. Rounding outwards, with two extra units on both sides for the convention on $\operatorname{li}$, gives
$$
10977891348982830246\cdot10^{19}\ \le P\le\
10977891348982830320\cdot10^{19}.
$$
The entire interval lies strictly between $4{,}788{,}207{,}648{,}612^3$ and $4{,}788{,}207{,}648{,}613^3$. For every exponent $4\le k\le126$ a corresponding pair of consecutive $k$th powers straddles even the wider interval below. A base of at least two with exponent at least 127 already exceeds its upper endpoint. The code finds a proposed lower base by exact integer roots and checks both bounding powers. Lean checks the inequalities and uses monotonicity in the base and exponent. [Two arithmetic evaluations](ten_billion_powers.py) · [Formal deduction](TenBillionPowers.lean)

The possible square roots in the displayed, rounded interval are the 36 consecutive integers from $10{,}477{,}543{,}294{,}581{,}430{,}765$ through $10{,}477{,}543{,}294{,}581{,}430{,}800$. Each has an explicit proper divisor between 2 and 48,677. Lean checks divisibility and both strict inequalities for every proposed divisor. Thus the exclusion of prime squares needs only the basic Schoenfeld interval. [Divisor witnesses](ten-billion-powers.json) · [Kernel proof](TenBillionPowers.lean)

The tighter prime-count interval gives 26 roots. Factoring these 26 shows that each has a prime $p\ge177{,}887$ to exponent exactly one. Hence $p^2\mid P$ and $p^3\nmid P$ for some such prime if $P$ is square. The threshold is sharp within this interval. The root ending in 791 has largest prime factor 177,887. The verifier multiplies every factorization back and proves the primality of its factors with recursive Lucas certificates. For each odd prime candidate $p$, its listed generator has order $p-1$ modulo every prime divisor of $p$, as follows from the modular power and gcd tests at the prime divisors of $p-1$. This forces each prime divisor of $p$ to be at least $p$. [Prime certificates](ten-billion-powers.json) · [Verifier](ten_billion_powers.py) · [Tighter enclosure](triangular-window.md)

The Logan calculation with all zeros on the critical line also tightens the prime-count interval to
$$109778913489828302547655589861732244918\le P\le109778913489828303106618304070616439762.$$
It leaves the same 26 possible squares. Use $c=8$ and $H=28{,}284{,}271{,}247{,}461{,}900{,}976$. Here the full far tail is on the line, so the bound from applying Büthe at argument 2 suffices on its own. The low and high signed phase bounds come from the earlier triangular calculation. Allow twice the one-sided reciprocal sum for the change from $t^\rho$ to $t^\rho-1$. [Logan radius and tail proof](powerful-roots.md#the-prime-counts-at-the-remaining-pairs) · [Refined interval verifier](ten_billion_powers.py)

## A bound using only the finite zero verification

Johnston's Theorem 4.1 and Table 2 already suffice to exclude every exponent at least four. With $a=10^5$, $K=1.16\cdot10^{-5}$ and $t=10^{40}$, the required height $K\sqrt{t/(\log t)^3}$ is below $1.32\cdot10^{12}$. The verified height is $3\cdot10^{12}$. The published bound $|\pi(t)-\operatorname{li}(t)|<10^5\sqrt{t}\log t$ places $P$ between $1097789134889\cdot10^{26}$ and $1097789134908\cdot10^{26}$. The Lean comparisons for all exponents from four onward use this wider interval. [Johnston, Theorem 4.1 and Table 2](https://arxiv.org/pdf/2109.02249#page=9) · [Integer comparisons](TenBillionPowers.lean)

A second calculation narrows the interval. Set $H=3\cdot10^{12}$, $c=38$ and $\varepsilon=c/H$. In Büthe's smoothed explicit formula for the half-weighted Chebyshev function, bound the whole zero sum up to $H$ using $\operatorname{Re}\rho=1/2$ for the nontrivial zeros in that range and
$$
\sum_{0<|\gamma|\le H}\frac{1}{|\gamma|}\le \frac{\log^2(H/(2\pi))}{2\pi}.
$$
Each numerator $t^\rho-1$ has modulus at most $q+1$ and the smoothing weight is at most one. For the remaining zeros use Proposition 3 at $t$ and at 2. Proposition 4 with $\alpha=0$ gives the smoothing error. These three bounds and an allowance of four give the radius $R$ used in the code for the deviation from $t$. [Büthe, Propositions 2–4](https://arxiv.org/pdf/1410.7015) · [Johnston, Lemmas 2.1–2.3](https://link.springer.com/article/10.1007/s11139-022-00616-x) · [Finite zero verification](https://doi.org/10.1112/blms.12460)

For the ordinary Chebyshev function the possible endpoint addition is at most $L/2$. Apply the finite-height bound for $D=J(t)-\operatorname{Ei}(L)-(\psi(t)-t)/L$. The positive correction $J(t)-\pi(t)$ is at most $132q$ by summing the trivial upper bound $q$ over the higher exponents. The resulting integer endpoints both lie inside
$$
1097789134895\cdot10^{26}\ \le P\le\
1097789134901\cdot10^{26}.
$$
This suffices for every exponent at least four. The proof uses no individual zero ordinates or exact counts at smaller arguments. The analytic enclosures are written proofs with Arb computations at 160 and 224 bits. The Lean file starts from the integer enclosures. [Prime-count conversion](power-windows.md#what-the-two-large-prime-square-candidates-would-imply) · [Reproduction](ten_billion_powers.py)

~~~sh
python3 ten_billion_powers.py
python3 ten_billion_powers.py --independent
lake env lean -DwarningAsError=true TenBillionPowers.lean
~~~
