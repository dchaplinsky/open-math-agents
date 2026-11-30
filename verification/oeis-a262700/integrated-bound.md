# A sharper integral bound for the quartic search

The two-million-zero computation encloses $\pi(n)$ at each of 48 arguments $n=y^4$. Its partial-summation term is the integral of $(\theta(t)-t)w(t)$ from $a=10^{19}$ to $n$, where $w(t)=1/(t\log^2 t)$. The previous radius for that term was $(\sqrt n-\sqrt a)/(4\pi)$. Integrating the explicit formula for $\psi$ once gives enough cancellation to exclude three additional candidate values by intervals. One of the three already had an exact count. [Previous enclosure](zero-screen.md) · [Refinement code](integrated_bounds.py)

## Bounding the primitive

Write $G(t)=\int_a^t(\psi(u)-u)\,du$. The integrated von Mangoldt formula gives

$$
G(t)=-\sum_\rho\frac{t^{1+\rho}-a^{1+\rho}}{\rho(1+\rho)}
-(t-a)\log(2\pi)-\frac12\int_a^t\log(1-u^{-2})\,du .
$$

The integrated series converges absolutely on compact positive intervals bounded away from one, and continuity supplies the formula at integer endpoints. The subtraction at $a$ cancels the integration constant. Let $N(T)$ count zeros of positive ordinate up to height $T$, with multiplicity. Use the unconditional bound $N(T)\le T\log T/(2\pi)$ for $T>15$. Integration by parts against $u^{-2}$, dropping the nonpositive boundary term at $T$, gives

$$
\sum_{|\gamma|>T}\frac1{\gamma^2}\ \le\ \frac{2(\log T+1)}{\pi T}.
$$

FLINT computes the zero counts at 14 and 15 as zero and one. The certified brackets also place the first positive zero above 14 and the second above 15. Thus the sum of $1/\gamma^2$ over all signed ordinates is at most $2/14^2+2(\log15+1)/(15\pi)<1/4$. [Dudek, equation (3), the integration in Lemma 4, and equation (6)](https://arxiv.org/pdf/1402.6417#page=3) · [Certified bracket construction](certify_zeros.py)

Set $H=3\cdot10^{12}$ and $k=(\log H+1)/(\pi H)$. For $|\gamma|\le H$, the verified real part is $1/2$. Each denominator has absolute value at least $\gamma^2$. The contribution from these zeros to the sum at $t$ has absolute value at most $t^{3/2}/4$. Above $H$, symmetry pairs the real parts $\beta$ and $1-\beta$ at the same ordinate. Convexity gives $t^\beta+t^{1-\beta}\le t+1$ for $t\ge1$. Summing the absolute majorants therefore bounds the contribution above $H$ by $k(t^2+t)$. The constant term costs less than $2(t-a)$ and the absolute value of the trivial-zero integral with its coefficient is below one for $a\ge10^{19}$. It follows that

$$
|G(t)|\le B(t)+B(a),\qquad B(t)=t^{3/2}/4+kt^2+(2+k)t+1 .
$$

The high-zero estimate allows every $0<\beta<1$. [Platt and Trudgian, verified height](https://arxiv.org/abs/2004.09765)

## Partial summation and the numerical check

Since $w$ decreases and $G(a)=0$, integration by parts gives

$$
\left|\int_a^n (\psi(t)-t)w(t)\,dt\right|
\le B(n)w(n)+B(a)w(a)+\int_a^n B(t)(-w'(t))\,dt .
$$

Also $0\le\psi(t)-\theta(t)=\sum_{j\ge2}\theta(t^{1/j})$. All arguments on the right are at most $\sqrt n<10^{19}$ here, where $\theta(v)\le v$. The square term contributes at most $\sqrt t$. The terms with $j\ge3$ each contribute at most $t^{1/3}$ and number at most $\log n/\log2$. Their total with the square term is at most $\sqrt t[1+\log n/(a^{1/6}\log2)]$. Thus the prime-power integral enters with a known sign. [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

The code partitions $[a,n]$ geometrically. On each piece it bounds reciprocal logarithms at the left endpoint and integrates the remaining powers of $t$ explicitly. To replace the old symmetric term in an integer-rounded enclosure it first allows one count on each side for the previous rounding. It intersects the result with the original interval. All endpoints use outward-rounded Arb operations.

Two runs, at 160 and 224 bits with distinct zero-sum enclosures and partitions, exclude the same 19 of the original 48 cases by intervals. A third run evaluates every low-zero trigonometric summand directly and confirms the three new interval exclusions. The target at $z=290{,}958$ lies 1,666,671,647 below the direct lower endpoint. At $z=785{,}478$ it lies 6,646,249,763 below that endpoint. The recorded exact counts lie inside every applicable enclosure. [160-bit intervals](integrated-intervals.csv) · [224-bit intervals](integrated-independent.csv) · [Direct sums](integrated-direct.csv) · [Combined check](check_candidates.py)

Using the inputs and python-flint version in the previous calculation, run

~~~sh
python3 integrated_bounds.py --base large-intervals.csv --output first.csv
python3 integrated_bounds.py --base large-independent.csv --output second.csv --bits 224 --partition 11
python3 direct_check.py --small large-intervals.csv --large first.csv --integrated --table zeros6.gz --certificate zero-certificate.json --output direct.csv --workers 3
cmp first.csv integrated-intervals.csv
cmp second.csv integrated-independent.csv
cmp direct.csv integrated-direct.csv
python3 check_candidates.py
~~~
