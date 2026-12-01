# The reduced fraction formed by a square root and its input

Suppose $x\ge2$ and $\pi(x^4)=m^2$. Write $m/x=p/q$ in lowest terms with $q>0$. Then **$p\ge 25{,}168$**. Equivalently, $m\ge 25{,}168\gcd(m,x)$. The previous first ratio was $23{,}415/2$. Its only candidate input was $77{,}674$, where the exact prime count is $826{,}950{,}808{,}015{,}879{,}495\equiv3\pmod4$. Every integer square is zero or one modulo four. At the earlier integral ratio $22{,}257$, the count at the only candidate input $152{,}110$ missed the proposed square by $5{,}477{,}812{,}506$. The first open ratio in this certificate is $p/q=25{,}168/1$, requiring $x=172{,}948$ and $m=4{,}352{,}755{,}264$. [Finite reduction in Lean](ReducedSlopes.lean) · [Candidate list](reduced-slope-candidates.csv) · [Recorded measurements](reduced-slope-checks.csv)

## A finite test for infinitely many inputs

The elementary Chebyshev bound $x^4<8\pi(x^4)\log x$ and $qm=px$ give

$$
(qx)^2<8p^2\log x .
$$

Assume $p\le150{,}000$. Put $B=2^{21}$, so $\log B<15$ and $120(150{,}000)^2<B^2$. If $x\ge B$, the inequality $\log(x/B)\le x/B-1$ gives $\log x<15x/B$. The preceding square bound would then give $x^2\le(qx)^2<Bx\le x^2$. Thus $x<B$ and $(qx)^2<120p^2$, implying $qx<11p$. Lean checks this finite restriction directly against Mathlib's ordinary prime-counting function. The previously verified strict increase of $\pi(x^4)/x^3$ also implies $\pi(x^4)/x^2$ strictly increases, so any given slope occurs at most once. [Kernel proof](ReducedSlopes.lean) · [Monotonicity proof](prime-ratio.md)

The search uses the previously verified exclusion through 23,074 and the sharper prime-power windows through 56,234. At larger inputs the finite estimates of Platt–Trudgian and Johnston enclose $\pi(x^4)$ for every $x<1{,}650{,}000$ required here. One implementation visits each $x$, lists the squares in its interval and reduces each $m/x$. The other visits reduced denominators $q$ and multiples $x=qd$, testing coprime numerators $p$ with $(pd)^2$ in the interval. The two candidate tables agree byte for byte. Of the 133 candidates, two are at or below 56,234. Signed sums over the first 2,001,052 zeta zeros exclude 57 of the other 131. Extending the sums to height 44 million excludes another 21. These 78 exclusions use only the established finite verification of RH through height $3\cdot10^{12}$. Exact counts and modular checks bring the current ledger to 99 exclusions, leaving 34 of the 133 pairs. [Two enumerations](reduced_slopes.py) · [Earlier finite windows](power-windows.md) · [Johnston, Proposition 3.1](https://link.springer.com/article/10.1007/s11139-022-00616-x) · [Zero-sum method](zero-screen.md)

## Two larger inputs

The table gives all square roots still consistent with the new 224-bit intervals. A separate 192-bit computation gives the same endpoints for the roots. At 629,734 the independently checked even parity leaves precisely four possible roots. The odd parity at 2,503,191 leaves six roots, including the prime-square target. [Interval certificate](slope-zero-certificate.json) · [Verifier](slope_zero_windows.py) · [Parity evidence](power-output-roots.md#all-composite-prime-power-roots-through-one-trillion)

| Input | First possible root | Last possible root | Remaining roots |
| ---: | ---: | ---: | --- |
| 629,734 | 54,787,360,486 | 54,787,360,492 | 486, 488, 490 and 492 as the final three digits |
| 2,503,191 | 823,369,315,605 | 823,369,315,615 | 605, 607, 609, 611, 613 and 615 as the final three digits |

For these two intervals use the triangular average and the classical Riemann hypothesis. For each integer mean-shift parameter between 4 and 12, the verified-zero cutoff lies below one quarter of the smoothing height. Charge the bound $F\le1$ up to $H$ and integrate its correction over the cells from $1/4$ to 128. The integrated cell weight is affine in $\log(H/(2\pi))$, so its two coefficients can be calculated once per mesh. Taking the smallest of the nine upper bounds preserves the enclosure. Both precisions recompute the low and high signed zero sums with different techniques. [Triangular kernel and quadrature](triangular-window.md#a-triangular-average) · [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

Write $t=x^4$, $L=\log t$, $s=\sqrt t$ and $J(t)=\sum_{j\ge1}\pi(\lfloor t^{1/j}\rfloor)/j$. The higher-power correction $J(t)-\pi(t)$ is an exact rational. Each endpoint passes two integer-root implementations and each smaller prime count agrees under Gourdon 9.1 and Deleglise–Rivat 7.10. In the bound for $D(t)=J(t)-\operatorname{li}(t)-(\psi(t)-t)/L$, full RH allows $k=0$ in the primitive estimate, since every nontrivial zero has real part $1/2$. With $a=10^6$ and $A=1/20+2/\sqrt a+a^{-3/2}$ it gives $|D(t)|\le145+(13/3)As/L^2$. This uses the checked upper bound $1/20$ on the two-sided sum of reciprocal squares of zero ordinates. Subtracting the exact correction produces the integer prime-count endpoints recorded in the certificate. [Partial-summation proof](power-windows.md#what-the-two-large-prime-square-candidates-would-imply)

A separate argument shows that outside a single set with $O((\log X)^7)$ inputs through $X$, the normalized roots $\sqrt{\pi(x^4)}/x$ have strictly decreasing secant slopes. This imposes a spacing condition on triples and a quantitative bound on hits with small denominator. [Analytic proof](slope-concavity.md)

~~~sh
python3 reduced_slopes.py
python3 reduced_slopes.py --independent
python3 slope_zero_windows.py
python3 slope_measurements.py
~~~

For a raw-data replay of the finite zero windows, pass the verified Odlyzko table with `--zero-table`, the five regenerated bracket directories in height order with `--bands` and the compiled grid program with `--library`. The two larger cases use both fixed-point tables in C and direct sums in Python and Arb. The executable checks in `slope_measurements.py` accept `--gourdon`, `--deleglise-rivat` and `--parity`. [Raw-data construction](zero-screen.md) · [Exact-count verifier](slope_measurements.py)
