# Excluding the prime fourth power at input 400,312,915

At $x=400{,}312{,}915$ the number of primes up to $x^4$ cannot equal $134{,}608{,}679^4$. This leaves **six** possible square roots among all 152,043,591 composite prime powers through $10^{19}$, across every integer input. The candidate table lists the six inputs and their prime bases. Other square roots at this particular input are part of the unrestricted question. [Candidate table](fourth-lattice.md) · [Certificate](shifted-chebyshev-certificate.json)

Write $t=x^4$, $q=x^2$ and $W=(\psi(t)-t)/q$, where $\psi(t)=\sum_{p^j\le t}\log p$. The proposed equality requires $173.72\le W\le173.73$. Two computations give upper bounds **173.1142** and **173.0984**. Both use a signed sum through zeta-zero height **60,777,216**. The first calculation uses a Mellin integral and the second uses outward-rounded numerical quadrature. [Necessary interval](fourth-lattice-certificate.json) · [Verifier](shifted_chebyshev.py)

## Moving the averaging interval

Let $U=h(v+\theta)$, where $v$ has density $1-|v|$ on $[-1,1]$, $h=c/q$, and $0<\theta<1$. Monotonicity gives
$$
\psi(t)\le \mathbb E\psi(te^U)+\mathbb E\!\left[\boldsymbol1_{U<0}\bigl(\psi(t)-\psi(te^U)\bigr)\right].
$$
This bounds the right-continuous function even at prime powers. When $z=-U/h>0$, the density in $z$ is $b-z$ on $[0,b]$, where $b=1-\theta$. On a cell $[l,r]$ the interval $(te^{-hz},t]$ lies in $(t-Y,t]$ with $Y=thr$. All cells in the calculation have $1<Y<t$. The Brun–Titchmarsh theorem with modulus one bounds the number of primes there by $2Y/\log Y$. Their total weight is at most that bound times $\log t$. The exact mass of the cell is $(r-l)(b-(r+l)/2)$. [Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

For $j\ge2$, at most $1+t^{1/j}(1-e^{-hz/j})\le1+qh/j$ integer bases can contribute a $j$th power there. Each prime base has logarithm at most $(\log t)/j$. With $J$ the bit length of the integer $t$, summing over $2\le j<J$ costs at most $(\log t)(1+\log J+qh)$, using $\sum_{j\ge2}j^{-2}<1$. We allow this entire bound in the average. The normalized change in the main term is $q(\mathbb E e^U-1)\le q\theta h+2qh^2e^{2h}$ by Taylor's theorem and $|U|\le2h$.

## The signed zeros and the remaining tail

Use the averaged von Mangoldt explicit formula at $te^U$. Integrating the explicit formula against the triangular density is justified by its integrated form. The averaged zero terms converge absolutely. The constant and trivial-zero terms contribute at most $3/q$ to the upper bound. For $\rho=1/2+i\gamma$ with $|\gamma|\le V$, replacing the multiplier $\mathbb E e^{\rho U}$ by one costs at most $2he^h$ per zero after division by $|\rho|$. This follows by integrating the derivative of $e^{\rho u}$ between zero and $U$. [Integrated explicit formula](https://arxiv.org/pdf/1402.6417#page=3) · [Verification of the Riemann hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

The exact multiplier is
$$
\mathbb E e^{\rho U}=e^{\rho h\theta}\left(\frac{\sinh(\rho h/2)}{\rho h/2}\right)^2.
$$
Write $F(z)=(\sin(z/2)/(z/2))^2$. The identity $|\sinh((a+iy)/2)|^2=\sinh^2(a/2)+\sin^2(y/2)$ and $4\sinh^2(h/4)<h^2$ imply
$$
\left|\frac{\mathbb E e^{\rho U}}{\rho}\right|\le
e^{h\theta/2}\left(\frac{F(h|\gamma|)}{|\gamma|}+\frac1{|\gamma|^3}\right).
$$
For the cubic reciprocals we use $V^{-1}\sum_{|\gamma|>V}\gamma^{-2}$ with the earlier explicit bound. Put $H=1/h$ and $d=0.28$. For $u\ge2\pi$, the count of positive ordinates differs from $u\log(u/(2\pi e))/(2\pi)+7/8$ by at most $d\log u$. Since $0\le F\le1$ and $|zF'(z)|\le4$, the derivative of $F(hu)/u$ is bounded in absolute value by $5/u^2$. Partial summation over the two signs therefore gives
$$
\sum_{|\gamma|>V}\frac{F(h|\gamma|)}{|\gamma|}
\le \frac1\pi\int_{V/H}^{\infty}F(z)\log(Hz/(2\pi))\,\frac{dz}{z}
    +\frac{2d(6\log V+5)}{V}.
$$
The endpoint term contributes $2d\log V/V$. [Lee and Nosal, equation (8)](https://arxiv.org/pdf/2312.05628#page=3) · [Reciprocal-square bound](triangular-window.md#a-triangular-average)

## Two integral calculations

For $0<s<1$, two integrations by parts in $F(z)=2(1-\cos z)/z^2$ give
$$
\int_0^\infty F(z)z^{s-1}dz=
\frac{2\Gamma(1+s)\cos(\pi s/2)}{s(1-s)(2-s)}.
$$
After subtracting $1/s$, the constant and linear terms are
$$
A=\frac32-\gamma_E,\qquad B=\tfrac12(A^2+5/4-\pi^2/12).
$$
They equal the integrals of $(F(z)-\boldsymbol1_{z<1})/z$ and of that function times $\log z$, respectively, by dominated convergence. Let $u=V/H$, $L_H=\log(H/(2\pi))$ and $L_V=\log(V/(2\pi))$. Including the factor $1/\pi$, the integral in the tail bound is at most
$$
\frac1\pi\left(\frac{L_H^2-L_V^2}{2}+A L_H+B+u^2(L_V/24+1/48)\right).
$$
Indeed $1-F(z)\le z^2/12$ because $F$ is the characteristic function of the centered triangular density, whose second moment is $1/6$. On $0<z<u$, the absolute logarithmic weight is at most $L_V+\log(u/z)$.

For the other calculation, use $F\le1$ up to $1/32$ and split $[1/32,128]$ into cells of width $1/512$. At the midpoint $m$ of each cell $[a,b]$ take the smaller of one and $F(m)+\min(1/3,2/a^2+8/a^3)/1024$. The derivative bounds follow from the first absolute moment $1/3$ of the centered triangular density and differentiation of $2(1-\cos z)/z^2$. Integrate the logarithmic weight exactly on each cell. Beyond $z=128$, use $F(z)\le4/z^2$. Both evaluations use interval arithmetic. [Two integral implementations](shifted_chebyshev.py)

## Finite phase calculation

The earlier certificates give enclosures for the signed sum from the first 2,001,052 positive zeros and the subsequent bands through 44,000,000. The earlier and new sums include conjugate pairs and their sign is subtracted in the explicit formula. Beyond 44,000,000 we certified **40,933,956** disjoint sign changes among **42,541,302** positive zeros through **60,777,216**. Nine brackets in each of **512** segments also receive direct FLINT endpoint checks. Each missed zero is charged its maximum possible contribution. Each segment has a SHA-256 digest and signed enclosures from two phase-bin sizes. The lower endpoints of the signed enclosures suffice for the upper bound on $W$. [Sign-change proof](grid-bound.md) · [Segment counts and digests](shifted-chebyshev-certificate.json)

For a segment starting at $a$ with $k$ disjoint brackets among $n$ zeros, write $r=16/2^{14}$. Store the center in grid ticks and round the reciprocal weight down in units of $2^{-40}$. The sine interval includes argument error at most $r\log t+2\pi(125000000\cdot2^{14}/2^{64}+1/(2B))$ for $B$ bins. Beyond the sine and reciprocal sums, the outward error for conjugate pairs is bounded by
$$
2k(r/a^2+2^{-40})+k/a^2+k/(2a^3)+2(n-k)/a.
$$
The last term charges the missing zeros. FLINT certifies $n$ from exact endpoint counts. The first computation uses 192-bit interval arithmetic, $B=2^{15}$, $c=21.75$, $\theta=0.280$ and 2,048 cells for Brun–Titchmarsh. The second uses 224 bits, $B=2^{16}$, $c=22$, $\theta=0.285$ and 4,096 cells.

## Reproduction

Run the following in the evidence directory with python-flint. The short verification uses the recorded signed intervals and recomputes the zero counts, the prime correction, the integral, and the final implication.

~~~sh
python3 shifted_chebyshev.py
python3 shifted_chebyshev.py --independent
~~~

To regenerate the additional bracket files, choose a local directory for the output and run the scanner below. Its default segment length is 32,768. The height ceiling is part of the integer arithmetic bound in the sign checks.

~~~sh
cc -O3 -shared -fPIC grid_signs.c -o grid_signs.so
python3 grid_zeros.py --start 44000000 --stop 60777216 --bound-height 125000000 --radius 16 --samples 8 --width 16 --bits 128 --workers 1 --output extended
python3 shifted_chebyshev.py --raw extended --library ./grid_signs.so
python3 shifted_chebyshev.py --independent --raw extended
~~~

For a full replay include the Odlyzko table using `--zero-table` and supply the five earlier bracket directories using `--earlier-bands` in height order. The independent computation can use arbitrary-precision Python integer summation for all the phase bins. [Earlier bands and generation steps](grid-bound.md) · [Odlyzko zero table](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)
