# A sufficient test at ten billion

Let $t=10^{40}$ and write $W=(\psi(t)-t)/10^{20}$, where $\psi(t)=\sum_{p^j\le t}\log p$. Then

$$
-8.19876261<W<11.10158429
\quad\Longrightarrow\quad \pi(10^{40})\text{ is not a square}.
$$

The statement gives a sufficient bound on a different prime sum. The actual value of $W$ at this input is still unknown here. Each of the 26 previously possible square roots requires its own interval for $W$, of width at most $0.00000110$. The roots whose intervals lie nearest zero are consecutive. Monotonicity in the proposed square then gives the displayed test even without the outer root cutoff. [All 26 intervals](psi-targets.json) · [Earlier square-root enclosure](triangular-window.md)

| Proposed root at $t=10^{40}$ | Necessary interval for $W$ |
| ---: | --- |
| 10,477,543,294,581,430,782 | $[-8.19876371,-8.19876261]$ |
| 10,477,543,294,581,430,783 | $[11.10158429,11.10158539]$ |

The same argument at $t=2{,}503{,}191^4$, now with $W=(\psi(t)-t)/\sqrt t$, gives a sharper test for the last composite prime-power root through one trillion. The candidate $m=907{,}397^2$ would require

$$
-16.64998890\le W\le-16.64998719 .
$$

At $t=629{,}734^4$ the analogous prime-square target would require $1.27950598\le W\le1.27950786$. Its even prime-count parity already excludes that odd root. The certificate also includes the other proposed roots at both inputs. [Root and parity results](reduced-slopes.md#two-larger-inputs) · [Verifier](psi_targets.py)

## Subtracting two explicit formulas

Put $L=\log t$, $s=\sqrt t$, $J(t)=\sum_{j\ge1}\pi(\lfloor t^{1/j}\rfloor)/j$ and

$$
D(t)=J(t)-\operatorname{Ei}(L)-(\psi(t)-t)/L.
$$

At a prime power $t=p^j$, moving from half weight to full weight increases $J$ by $1/(2j)$ and $\psi/L$ by exactly the same amount. The two endpoint corrections cancel. Subtract the von Mangoldt explicit formula from Riemann's formula for $J$ at the same symmetric zero cutoff. The result is

$$
D(t)=-\log2+\frac{\log(2\pi)}{L}
 + I(t)+\frac{\log(1-t^{-2})}{2L}
 +\sum_\rho\left(\frac{t^\rho}{\rho L}-\operatorname{Ei}(\rho L)\right),
\qquad
I(t)=\int_t^\infty\frac{dv}{v(v^2-1)\log v}.
$$

The sum pairs conjugate zeros. Replacing $1/\log v$ by $1/L$ inside the positive integral shows that the two elementary correction terms together lie between $\log(1-t^{-2})/(2L)$ and zero. After multiplying by $L/s$ their magnitude is at most $1/(st^2)$ for $t\ge2$. [Riemann's formula for the weighted prime count](https://www.claymath.org/wp-content/uploads/2023/04/Wilkins-translation.pdf#page=9) · [Von Mangoldt formula in Dudek, equation (3)](https://arxiv.org/pdf/1402.6417#page=3)

For $z=a+ib$ with $b\ne0$, the real part of $\operatorname{Ei}(z)$ equals the real part of the integral of $e^w/w$ along the horizontal line from $-\infty+ib$ to $z$. The branch constants are purely imaginary. Integrating once by parts shows that the real part of $\operatorname{Ei}(z)-e^z/z$ has absolute value at most $e^a/b^2$. Thus the paired series converges absolutely and locally uniformly for $t>1$. The formula extends to integers by continuity of the difference at every jump. Under the classical Riemann hypothesis, the contribution to $D(t)L/s$ from all zeros above height $V$, including both signs, has absolute value at most

$$
\frac{1}{L}\sum_{|\gamma|>V}\frac1{\gamma^2}.
$$

This decay in the square of the ordinate comes from subtracting the formulas before estimating their tails. It bounds the error in the conversion between $\psi$ and $\pi$. The individual value of $\psi(t)$ still has to be determined. [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Explicit reciprocal-square bound](power-windows.md#what-the-two-large-prime-square-candidates-would-imply)

## Numerical verification

Take $V=65{,}536$. The certified brackets contain exactly 86,078 positive ordinates below this height. For each of them use $k$ terms of the expansion of $\operatorname{Ei}(z)$ by successive integrations by parts. The omitted integral has real part of magnitude at most $k!e^a/|b|^{k+1}$. The normalized total error from these low zeros is at most $k!/(20\cdot14^{k-1} L^k)$ because all ordinates exceed 14 in absolute value and their two-sided reciprocal-square sum is less than $1/20$. [Certified low zeros](zero-certificate.json) · [Proof of the reciprocal-square bound](power-windows.md#using-the-bounds-for-the-chebyshev-function)

The 160-bit run uses four terms, complex exponentiation and ascending ordinates. The 224-bit run uses six terms, real sine and cosine, Horner evaluation and descending ordinates. Both compute the smaller prime counts in $C=J(t)-\pi(t)$ from the verified endpoint tables or a sieve. At a square hit the exact identity is $W=(m^2+C-\operatorname{Ei}(L))L/s-D(t)L/s$. Outward rounding gives the intervals above. Two direct sieves at $16^4$ and $30^4$ check the correction against actual $J$ and $\psi$, including the prime-power endpoint at $16^4$. [Arithmetic and raw-data replay](psi_targets.py) · [Source for $\pi(10^{20})$ and the smaller counts](prime_power_bits.py)

~~~sh
python3 psi_targets.py
python3 psi_targets.py --zero-table /path/to/odlyzko-zeros6.gz
~~~
