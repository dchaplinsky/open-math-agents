# Powerful square roots of quartic prime counts

If $\pi(x^4)=m^2$, either some prime divides the count to exponent exactly two, or $m$ has the form $a^2b^3$ for a unique positive $a$ and squarefree positive $b$. The second possibility says that $m$ is powerful, meaning every prime that divides it does so at least twice. This includes every perfect power $u^k$ with $u\ge1$ and $k\ge2$. The alternatives cover every positive square root. [Formal proof](PowerfulRoots.lean)

Of the **2,158,391 powerful roots through one trillion**, the exhaustive input search leaves 185 possible pairs, the signed zero sums exclude 96 of them, and direct counts and parity leave **76**. Every powerful root through **1,598,560,323** is excluded at every input. The first pair still allowed in this certificate is $x=103{,}653$, $m=1{,}598{,}560{,}324$. [All candidates and measurements](powerful-root-certificate.json) · [Enumeration](powerful_roots.py) · [Prime-count verifier](powerful_windows.py)

In particular, $\pi(x^4)=a^4$ is impossible for every integer $x\ge2$ and every $1\le a\le39{,}981$. Its square root would be $m=a^2$, which is powerful. The smallest remaining candidate with $m$ itself a square is $x=103{,}653$, $m=39{,}982^2$. [Remaining pairs](powerful-root-certificate.json)

The previous first candidate was $35{,}755^4$ at input $92{,}459$. The exact count there is $1{,}634{,}357{,}755{,}910{,}284{,}871 \equiv3\pmod4$. This excludes every square at that input. [Exact prime-count record](powerful-root-certificate.json)

At $x=98{,}356$, the parity computation gives an even prime count, while the proposed fourth power $37{,}983^4$ is odd. At the next candidate, $x=99{,}238$, the exact count is $2{,}155{,}364{,}163{,}378{,}033{,}786$ and differs from $38{,}316^4$ by $-3{,}260{,}578{,}950$. [Recorded measurements](powerful-root-certificate.json) · [Larger search for fourth powers](fourth-lattice.md)

## An exhaustive search in both variables

For each prime exponent $e$ in a powerful $m$, there is a unique decomposition $e=2u+3v$ with $u\ge0$ and $v\in\{0,1\}$. An even exponent gives $v=0$. An odd exponent is at least three, and gives $v=1$. Unique factorization gives $m=a^2b^3$ with $b$ squarefree. Conversely every such positive product is powerful. If a positive root fails this test, it has a prime factor to exponent one and its square has that factor to exponent two. Lean proves these implications, uniqueness, and the inclusion of perfect powers. [PowerfulRoots.lean](PowerfulRoots.lean)

One enumeration takes all squarefree $b\le10{,}000$ and $1\le a\le\lfloor\sqrt{10^{12}/b^3}\rfloor$. The other adjoins strictly increasing primes with arbitrary exponents at least two, stopping when their product exceeds the root limit. They generate identical sorted lists, checked by counting and hashing their eight-byte big-endian entries. At $x=2{,}800{,}000$ the certified lower prime count already exceeds $10^{24}$, so monotonicity covers every larger input. The previously checked contiguous prefix covers $x<25{,}474$. Both implementations examine the intervening inputs. [Enumerator and digest calculation](powerful_roots.py) · [Prefix evidence](power-windows.md)

For a faster initial enclosure, put $F(x)=\operatorname{Ei}(4\log x)$, $u=\log x$. For $x\ge25{,}474$ differentiation gives
$$
F^{(5)}(x)=\frac{-6/u^2+22/u^3-36/u^4+24/u^5}{x},\qquad |F^{(5)}(x)|<1/x .
$$
Use the Taylor polynomial of degree four at the start $a$ of each block of at most 256 inputs. Its remainder at $a+h$ has magnitude at most $h^5/(120a)$. Each Taylor coefficient is enclosed in a fixed-point interval of width $2/2^{40}$. The code allows all rounding errors. Johnston's unconditional error $x^2\log x/(2\pi)$ increases on each block. This cheap enclosure identifies the roots requiring evaluation of the pointwise Arb bounds. Below $x=56{,}235$ the existing prime-power windows also apply. The second enumeration evaluates the original interval independently at every integer input at 192 bits and checks that successive enclosures are disjoint. Both produce the identical 185 pairs. [Johnston, Corollary 3.3](https://link.springer.com/article/10.1007/s11139-022-00616-x) · [Independent replay](powerful_roots.py)

## The prime counts at the remaining pairs

For $t=x^4$, $q=x^2$ and $L=\log t$, compute the exact rational correction $C=J(t)-\pi(t)=\sum_{e\ge2}\pi(\lfloor t^{1/e}\rfloor)/e$. Independent integer-root computations and prime counts check all 1,600 arguments. The largest is 7,560,767,599,225. With $S$ the signed sum of $(t^\rho-1)/\rho$ through height 44 million, Büthe's smoothed explicit formula puts the half-weighted Chebyshev function between $t-S-R$ and $t-S+R$. We evaluate the low 2,001,052 zeros and 99,076,598 higher brackets. The enclosure charges unbracketed zeros at their full possible weight. The ordinary endpoint gains at most $L/2$. Substituting these endpoints in $\pi(t)=\operatorname{Ei}(L)-C+(\psi(t)-t)/L+D(t)$ uses the previously proved finite-height bound for $D(t)$. [Prime-count conversion](power-windows.md#what-the-two-large-prime-square-candidates-would-imply) · [Raw zero certificates](grid-bound.md) · [Büthe, Propositions 2–4](https://arxiv.org/pdf/1410.7015)

The computation tries several Logan parameters $c$ and cutoffs $H=c/\varepsilon\le T_0=3\cdot10^{12}$. The low-weight correction, unsigned middle sum and smoothing bound are as in the earlier computation. Here is an extra upper bound for the far tail when $2H\le T_0$. Write
$$K=\frac{0.16}{\sinh c}\exp(0.71\sqrt{c\varepsilon})\log(3c)\log H.$$
Büthe bounds the absolute tail at argument 2 by $3K$. For zeros on the critical line $|2^\rho|=\sqrt2$ and $|t^\rho-1|\le q+1$. The part on the line above $H$ and through $T_0$ therefore costs at most $3(q+1)K/\sqrt2$. [Published tail bound](https://arxiv.org/pdf/1410.7015#page=5)

Beyond $T_0$ write the Logan argument as $\gamma+i\delta$ with $|\delta|\le1/2$ and $z^2=\varepsilon^2(\gamma+i\delta)^2-c^2$. For $|\gamma|\ge2H$ and $|\gamma|\ge1$, the real part of $z^2$ is at least $\varepsilon^2\gamma^2/2$. Choose the square root with positive real part. Then $\operatorname{Re}z\ge\varepsilon|\gamma|/\sqrt2$, and the identity $2\operatorname{Re}z\operatorname{Im}z=2\varepsilon^2\gamma\delta$ gives $|\operatorname{Im}z|\le\varepsilon/\sqrt2$. Thus $|\sin z|<2$ and the normalized Logan factor is bounded by $3H/(|\gamma|\sinh c)$. The functional equation pairs real parts $\beta,1-\beta$ at each ordinate and $t^\beta+t^{1-\beta}\le t+1$. With $B(T_0)$ the two-sided bound for $\sum_{|\gamma|>T_0}\gamma^{-2}$, the remaining cost is at most $3H(t+3)B(T_0)/(2\sinh c)$. We use the smaller of the resulting radius and Büthe's unrestricted tail bound at each admissible height. The 96 exclusions below the trillion-root limit require only the finite zero verification. [Radius calculation and exact-count checks](powerful_windows.py) · [Reciprocal-square bound](power-windows.md#what-the-two-large-prime-square-candidates-would-imply)

## How often could a powerful root occur?

The number of powerful roots $m\le M$ for which $\pi(x^4)=m^2$ for some integer $x\ge2$ is
$$
O\!\left(M^{5/12}(\log M)^{-1/8}\right).
$$
There are already $\lfloor\sqrt M\rfloor$ perfect squares among the powerful roots, so the proportion that can occur tends to zero. This argument uses the classical Riemann hypothesis in Schoenfeld's estimate. [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Inverse prime-count estimates](power-output-roots.md#inverting-the-prime-count-bound)

On $M<m\le2M$ put $L=\log M$ and write $m=a^2 b^3$. For fixed $b$ the parameter $a$ lies in $(Y,\sqrt2Y]$ with $Y=\sqrt M/b^{3/2}$. Let $W(v)$ solve $\operatorname{li}(W(v)^4)=v^4$. The inverse estimates give $W''(v)\asymp 1/(v(\log v)^{3/4})$. Schoenfeld's interval at a possible input implies $\|W(b^{3/2}a)\|\ll \delta=M^{-1/2}L^{7/4}$, by dividing the prime-count error by the derivative of $\operatorname{li}(x^4)$. Here $\|z\|$ denotes the distance to the nearest integer. The second derivative in $a$ is comparable to $\lambda=b^3/(\sqrt M L^{3/4})$ with absolute comparison constants, since $b^{3/2}a\asymp\sqrt M$ uniformly.

The second-derivative test at integer frequency $h$ gives the normalized exponential-sum bound $O(\sqrt{h\lambda}+1/(Y\sqrt{h\lambda}))$. Erdős–Turán with cutoff of order $\lambda^{-1/3}$ bounds the count on this parameter interval by $O(Y\delta+Y\lambda^{1/3}+\lambda^{-1/2}+1)$. For $\lambda$ bounded below, the trivial count gives the same bound. Summing over $b\le B$ costs
$$O\!\left(L^{7/4}+M^{1/3}B^{1/2}L^{-1/4}+M^{1/4}L^{3/8}+B\right).$$
For $b>B$ the number of roots is at most $\sum_{b>B}\sqrt{2M}/b^{3/2}\ll\sqrt{M/B}$. Taking $B=\lfloor M^{1/6}L^{1/4}\rfloor$ and summing dyadic blocks gives the asserted bound. [Second-derivative estimate, §3.1](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

~~~sh
python3 powerful_roots.py
python3 powerful_roots.py --independent
python3 powerful_windows.py
python3 powerful_windows.py --independent
lake env lean -DwarningAsError=true PowerfulRoots.lean
~~~

For a raw replay give the verifier the Odlyzko table with `--zero-table`, the five regenerated bracket directories in order with `--bands` and the compiled grid program with `--library`. Use `--primecount` with `--algorithm gourdon` or `--algorithm deleglise-rivat` to recompute the recorded counts. The `--parity-binary` option reproduces the separate modular checks. [Raw-data construction](grid-bound.md#reproduction) · [Parity program](prime-parity.md)
