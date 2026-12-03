# Squares whose roots contain a large square factor

For every integer $2\le x\le10^{10}$ and every $b\ge2$, **$\pi(x^4)\ne b^{2e}$ for all $e\ge3$**. In fact, for every input $x\ge2$, no root $m\le 11\cdot10^{18}$ of the form $m=b^e$ with $e\ge3$ can satisfy $\pi(x^4)=m^2$. Two certified searches leave just the proposed sixth powers $831^6$ and $973^6$. Gourdon 9.1 and Deleglise–Rivat 7.10 independently give the two exact counts in the table. [Certificate](higher-root-certificate.json) · [Verifier](higher_root_powers.py)

| Input $x$ | Proposed count | Actual $\pi(x^4)$ | Actual minus proposed |
| ---: | ---: | ---: | ---: |
| 61,370 | $831^6$ | 329,310,922,379,749,901 | −5,569,278,580 |
| 78,188 | $973^6$ | 848,549,220,855,211,158 | −5,053,767,331 |

Among the **152,043,591** composite prime powers $m=p^e\le10^{19}$, only **six** could give a diagonal square after a shifted-average calculation rules out the seventh initial candidate. Each is $m=p^2$. Their only possible input and prime base are given below. Ordinary prime roots and roots having multiple distinct prime factors are part of the unrestricted question. [Class enumeration](fourth-lattice-certificate.json) · [Measurement and primality checks](fourth_lattice_results.py)

Let $\psi(t)=\sum_{p^j\le t}\log p$, with the sum over primes and positive powers. The last column gives the interval in which the deviation $W(x)=(\psi(x^4)-x^4)/x^2$ must lie for the proposed equality. Verifying $|W(x)|\le7$ at these six inputs would rule out every composite prime-power root through $10^{19}$. For $t=x^4$, $L=\log t$, and $C=J(t)-\pi(t)$, the partial-summation inequality below gives $W(x)=(L/x^2)(p^4+C-\operatorname{Ei}(L))+E$ at a hit, with $|E|$ at most $L/x^2$ times the stated integral error. The verifier rounds both endpoints outward to hundredths in two computations. [Deviation bounds](fourth_lattice_windows.py) · [Numeric certificate](fourth-lattice-certificate.json)

| Only possible $x$ | $p$ in $\pi(x^4)=p^4$ | Required $W(x)$ |
| ---: | ---: | ---: |
| 2,503,191 | 907,397 | [−16.66, −16.64] |
| 9,128,728 | 3,239,051 | [−55.30, −55.28] |
| 22,963,667 | 8,032,967 | [19.61, 19.63] |
| 116,088,797 | 39,679,441 | [39.85, 39.87] |
| 1,196,626,891 | 396,931,427 | [7.44, 7.45] |
| 1,347,377,579 | 446,296,897 | [−93.44, −93.43] |

At $x=400{,}312{,}915$ the initial candidate $134{,}608{,}679^4$ requires $W(x)\ge173.72$. Two certified upper bounds give $W(x)\le173.1142$ and $W(x)\le173.0984$. This eliminates the proposed equality. [Shifted-average proof and reproduction](shifted-chebyshev.md)

At the first input an exact divisor sum gives **odd** parity for the prime count. This leaves the six roots ending in 605, 607, 609, 611, 613 and 615 inside the tighter prime-count interval. The root $907397^2$ ends in 609. [Parity calculation](power-output-roots.md#all-composite-prime-power-roots-through-one-trillion) · [Tighter interval](reduced-slopes.md#two-larger-inputs)

## Bracketing the higher powers

Every exponent $e\ge3$ is divisible by four or by an odd prime. Thus it suffices to check these exponents through $\lfloor\log_2(11\cdot10^{18})\rfloor$. The previously established bound excludes every positive root through 121,682,666. For each exponent $k$ checked here, two integer-power inequalities identify the first and last bases $b$ with $121682666<b^k\le11\cdot10^{18}$. There are 2,287,981 base/exponent pairs. A strict upper bound on $\pi(u^4)$ below $b^{2k}$ and a strict lower bound on $\pi((u+1)^4)$ above $b^{2k}$ exclude the target at all inputs by monotonicity. When the inner bounds overlap, strict bounds at $u-1$ and $u+2$ restrict the search to $u,u+1$. Every proposed bracket passes its integer checks. [Exponent reduction and adjacent-input theorem in Lean](FourthLattice.lean) · [Earlier root bound](power-windows.md)

For a quick enclosure put $F(x)=\operatorname{Ei}(4\log x)$. In a block with left endpoint $b_0$ and length $h$, round the coefficients of the fourth-degree Taylor polynomial of $F$ down in units of $2^{-96}$ and enclose the rounding error. With $u=\log x>10$ the fifth derivative is $(-6u^{-2}+22u^{-3}-36u^{-4}+24u^{-5})/x$, of magnitude below $1/b_0$. The Taylor remainder is at most $h^5/(120b_0)$. Add the Schoenfeld error at the upper end of the block and an allowance for the convention for $\operatorname{li}$. The first run uses left Taylor expansions at 320 bits. The second uses right expansions on a finer grid at 384 bits. Floating-point guesses select the proposed integer neighbors. The interval checks prove their sufficiency. At the two surviving inputs the earlier signed-zero bounds already miss both targets. For $x>10^{10}$ the output-bound statement follows from the same brackets. For $x\le10^{10}$ a Schoenfeld upper bound at the final input is strictly less than $(11\cdot10^{18})^2$. [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [Classical RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Earlier intervals](powerful-root-certificate.json)

## Finding fourth powers with a squarefree coefficient

Every positive integer $m$ can be written uniquely as $m=da^2$ with $d$ squarefree. For a fixed $d$ we test $\pi(x^4)=d^2a^4$. The search covers all $x\le10^{10}$ for $d=1$, all $x\le10^9$ for $d=2$, and all $x\le10^8$ for every other squarefree $d\le19$. The earlier unrestricted prefix covers $x<27723$. Across the thirteen classes two enumerations agree on all 1,268 pairs surviving the initial intervals. A signed sum over the first 2,001,052 positive zeta zeros leaves 883. The table records the effect of the remaining checks. [Integer decomposition in Lean](FourthLattice.lean) · [Candidate search](fourth_lattice.py) · [Certified signed windows](fourth-lattice-windows.csv)

| Squarefree $d$ | Inputs through | Initial pairs | After signed window | After initial checks |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 10,000,000,000 | 408 | 318 | 296 |
| 2 | 1,000,000,000 | 194 | 129 | 123 |
| 3 | 100,000,000 | 100 | 70 | 65 |
| 5 | 100,000,000 | 78 | 50 | 48 |
| 6 | 100,000,000 | 72 | 47 | 46 |
| 7 | 100,000,000 | 77 | 45 | 43 |
| 10 | 100,000,000 | 58 | 36 | 35 |
| 11 | 100,000,000 | 49 | 27 | 25 |
| 13 | 100,000,000 | 42 | 29 | 29 |
| 14 | 100,000,000 | 56 | 37 | 37 |
| 15 | 100,000,000 | 44 | 32 | 32 |
| 17 | 100,000,000 | 47 | 33 | 33 |
| 19 | 100,000,000 | 43 | 30 | 30 |

For $d=1$ the left-tangent run used 1,615,681 blocks and examined 807,792 integer points in the strips through ten billion. It returned 408 initial candidate pairs. The right-tangent implementation and its different block boundaries returned exactly the same pairs. Direct examination of every input through one million also gives the same 56 pairs in the overlap. In the previous exhaustive powerful-root study, all 76 preliminary square-root candidates from the overlap $x\ge27723$, $a\le10^6$ agree. A lower prime-count bound at $x=10^{10}+1$ already exceeds $10^{38}$. Hence the search for $d=1$ covers every $m=a^2\le10^{19}$ at **all** inputs. Primality tests on the remaining bases give seven initial prime squares. The shifted-average bound eliminates one. The number of composite prime powers through $M=10^{19}$ is exactly $\sum_{e=2}^{\lfloor\log_2 M\rfloor}\pi(\lfloor M^{1/e}\rfloor)$. Both Gourdon and Deleglise–Rivat give every summand. [Enumeration and small-count certificate](fourth-lattice-certificate.json)

For $27723\le x\le10^{10}$ set $L=4\log x$, $F=\operatorname{Ei}(L)$, $G=F^{1/4}/\sqrt d$ and $B=L e^{-L}\operatorname{Ei}(L)$. Then $40<L<93$ and
$$
1+L^{-1}<B<1+L^{-1}+3L^{-2},\qquad
G'=\frac{x^3}{L F^{3/4}\sqrt d},\qquad
\frac{xG''}{G'}=3-\frac4L-\frac3B.
$$
For the inequalities on $B$, compare $\operatorname{Ei}(L)$ with $e^L(L^{-1}+L^{-2})$ and $e^L(L^{-1}+L^{-2}+3L^{-3})$. At 40 the strict inequalities follow from directed interval arithmetic. The lower comparison has derivative smaller than $e^L/L$ and the upper one has derivative greater by $e^L(1-9/L)/L^3$. Substitution gives $0<-G''<1.1/(xL^{5/4}\sqrt d)<1/(80x\sqrt d)$. Schoenfeld gives an error $E=x^2 L/(8\pi)$ on the prime count. Even allowing two extra units, $E+2<1.001E$ and $F-E-2>0.99F$ in this range. The mean-value theorem applied to the fourth root shows that a hit requires $|G(x)-a|<L^{7/4}/(90x\sqrt d)<32/(x\sqrt d)$. [Checked constants and tangent bounds](fourth_lattice.py)

At the left endpoint $b$ of an input block, round $QG(b)$ and $QG'(b)$ down to integers $B_0,T$ with $Q=2^{64}$ and certify rounding errors smaller than two. Concavity puts the curve below its tangent. Its maximum deviation on a block of width $H$ is at most $H^2/(160b\lfloor\sqrt d\rfloor)$. Approximate $T/Q$ by a reduced convergent $p/q$ with $q\le H$. For an integer offset $h$ the possible levels $j=qa-ph$ have finite bounds obtained by multiplying the two tangent inequalities by $q$. Each level restricts $h$ to the unique residue with $ph\equiv-j\bmod q$. Check all such points against the actual prime-count bounds. The second implementation uses the right tangent and counts integer points between its affine bounds with two Euclidean floor sums. Bisection enumerates the nonempty subintervals. Each method uses outward rounding throughout. [Integer inequalities in Lean](FourthLattice.lean) · [Both implementations](fourth_lattice.py)

## Sharpening the individual windows

Write $t=x^4$, $q=x^2$ and $J(t)=\sum_{j\ge1}\pi(\lfloor t^{1/j}\rfloor)/j$. The signed sum $S=\sum_{|\gamma|\le V}t^{i\gamma}/(1/2+i\gamma)$ uses $V=1132491$. The low-zero certificate isolates every zero at this height. For an ordinate with center $k/10^9$, multiply $k$ by $\lfloor2^{64}\log(t)/(2\pi 10^9)\rfloor$ modulo $2^{64}$. The leading 14 bits select a sine bin. The angular error is at most $10^{-7}\log(t)+2\pi(k_{\max}/2^{64}+2^{-14})$. Reciprocal weights and sine values are bounded in integers. For each conjugate pair, replacing $2\Re(t^{i\gamma}/(1/2+i\gamma))$ by $2\sin(\gamma\log t)/\gamma$ costs at most $\gamma^{-2}$. The sum of the absolute integer terms stays below $2^{63}$. The verifier offers a Python-integer replay, with raw-table hashes and selected integer cross-checks in the vector implementation. [Signed sum and error bounds](fourth_lattice_windows.py) · [Zero certificate](zero-certificate.json)

Intersect the triangular-window enclosures for mean-shift parameters 6, 9 and 12 with the Lee–Nosal bound on $|\psi(t)-t|$. At a prime-power endpoint the two one-sided averages still bound the right-continuous function $\psi$ by monotonicity. The earlier partial-summation proof gives
$$
\left|J(t)-\operatorname{Ei}(\log t)-\frac{\psi(t)-t}{\log t}\right|
 \le145+\frac{13}{3}\left(\frac1{20}+\frac2{1000}+\frac1{10^9}\right)\frac{q}{\log^2t}.
$$
For $J(t)-\pi(t)$ enclose $\pi(q)/2$ by Schoenfeld. The remaining positive terms are at most $t^{1/3}/3+t^{1/4}/4+(\operatorname{bitlength}(t)-5)t^{1/5}/5$. Subtract this interval before testing the candidate. At 192 and 224 bits all 1,268 rounded intervals agree. The finite bounds through Johnston's published range use his finite-height result. The larger numerical windows and the asymptotic estimate below use the classical Riemann hypothesis. [Triangular-average proof](triangular-window.md#a-triangular-average) · [Partial-summation proof](power-windows.md#using-the-bounds-for-the-chebyshev-function) · [Lee and Nosal](https://arxiv.org/abs/2312.05628) · [Johnston](https://doi.org/10.1007/s11139-022-00616-x) · [Independent RH check](https://math.mit.edu/~drew/shortgrh/)

## A bound uniform in the squarefree part

For $X$ sufficiently large and every positive squarefree integer $d$, the number of $X<x\le2X$ satisfying $\pi(x^4)=d^2a^4$ for some integer $a$ is
$$
 O\!\left(X^{2/3}d^{-1/6}(\log X)^{-5/12}\right).
$$
The implied constant is absolute. Write $L=\log X$ and let $W(v)$ satisfy $\operatorname{li}(W(v)^4)=v^4$. At any hit, $v=\sqrt d\,a\asymp X/L^{1/4}$, and the bound on $\pi(x^4)$ gives $|W(v)-x|\ll L^2/X$. This is less than one half for all sufficiently large $X$, so each $a$ can furnish at most one $x$. The earlier inverse calculation gives $W''(v)\asymp1/(v(\log v)^{3/4})$. Thus throughout the relevant interval in $a$, of length $O(Y)$ with $Y=X/(\sqrt d\,L^{1/4})$, the second derivative of $W(\sqrt d\,a)$ is comparable to $\lambda=d/(X L^{1/2})$. All comparisons are independent of $d$. [Inverse and derivatives](power-output-roots.md#inverting-the-prime-count-bound)

For $\lambda$ small, the second-derivative test at integer frequency $h$ bounds the exponential sum by $O(Y\sqrt{h\lambda}+(h\lambda)^{-1/2})$. Erdős–Turán with cutoff comparable to $\lambda^{-1/3}$ bounds the number within $O(L^2/X)$ of an integer by
$$
 O\!\left(1+YL^2/X+Y\lambda^{1/3}+\lambda^{-1/2}\right).
$$
For $\lambda$ bounded below use $O(1+Y)$. In the first range $Y\lambda^{1/3}=X^{2/3}d^{-1/6}L^{-5/12}$ dominates $\lambda^{-1/2}=\sqrt X\,d^{-1/2}L^{1/4}$ and $YL^2/X=L^{7/4}/\sqrt d$. The constant term is absorbed whenever a hit is possible since then $d\ll X^2/\sqrt L$. This proves the claimed uniform bound. [Robert, second-derivative estimate](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Montgomery and Vaughan, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

## Reproduction

Run the following from the evidence directory with python-flint. NumPy accelerates the optional raw phase computation and the initial numerical guesses. The Lean file checks the decomposition, the tangent-level implication and the higher-exponent and adjacent-input reductions. The analytic input and the large numerical computations are documented separately above.

~~~sh
python3 higher_root_powers.py --verify higher-root-certificate.json --numpy
python3 higher_root_powers.py --verify higher-root-certificate.json --independent
python3 fourth_lattice.py --verify fourth-lattice-certificate.json --method left
python3 fourth_lattice.py --verify fourth-lattice-certificate.json --method right
python3 fourth_lattice_windows.py --verify --inputs fourth-lattice-certificate.json --output fourth-lattice-windows.csv
python3 fourth_lattice_windows.py --verify --independent --inputs fourth-lattice-certificate.json --output fourth-lattice-windows.csv
python3 fourth_lattice_results.py
lake env lean -DwarningAsError=true FourthLattice.lean
~~~

For the raw low-zero replay add the published Odlyzko table using the zero-table option of the signed-window verifier. Its pure option checks every phase with arbitrary-precision Python integer arithmetic. The primecount option of the higher-power verifier recomputes both final counts. The same option of the class verifier recomputes all the small prime counts in the total of 152,043,591. [Odlyzko's tables](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)
