# Enclosing the 48 candidate prime counts

The original finite search supplied 48 triples $(z,x,y)$ and, for each triple, a required integer $v=z^4/\pi(x^4)$. A triple is excluded when $v$ lies outside an interval containing $\pi(y^4)$. Both endpoints in the CSV files are inclusive. [Original candidate search](screen.json)

The later computation extends the zero brackets through height 44 million. It includes the updated prime-count intervals for all 48 triples. [Extended calculation](grid-bound.md)

## Zeros used in the computation

The shorter calculation uses the first 16,384 positive ordinates of nontrivial zeros of the Riemann zeta function. FLINT isolated them and the next zero independently at 80-bit precision. We enclosed each ordinate between adjacent multiples of $2^{-32}$ and used 15,163 as a cutoff strictly between the last included zero and the next one. [Short-table calculation](zero_screen.py) · [FLINT zero isolation](https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html)

The larger calculation uses Andrew Odlyzko's published table to locate 2,001,052 disjoint intervals of radius $10^{-7}$. At **both endpoints of every interval** we evaluated the real Hardy $Z$ function with 72-bit ball arithmetic. Opposite signs give a zero on the critical line inside each interval. At height 1,132,491, above the last bracket, FLINT enclosed the total number of nontrivial zeros of positive ordinate in the singleton $\{2{,}001{,}052\}$. The matching count proves completeness and multiplicity one in every bracket. The calculation needs only the locally verified brackets. [Zero certificate](zero-certificate.json) · [Verification code](certify_zeros.py) · [Odlyzko's tables](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)

## From zeros to a prime count

Put $n=y^4$, $s=\sqrt n$ and $L=\log n$. We use Büthe's smoothed explicit formula for the Chebyshev function $\psi$. Write $H=c/\varepsilon$, take $H\le3\cdot10^{12}$, and write $\rho=1/2+i\gamma$ for zeros up to that height. Platt and Trudgian verified the real parts up to this finite height. The contribution above $H$ uses an unconditional tail bound. [Büthe, Propositions 2–4 and Lemma 3](https://arxiv.org/pdf/1410.7015) · [Platt and Trudgian](https://doi.org/10.1112/blms.12460)

For the zeros of ordinate below the chosen cutoff $U$, the signed sum is

$$S=2\sum_{0<\gamma<U}\operatorname{Re}\frac{s e^{iL\gamma}-1}{1/2+i\gamma}.$$

The smoothed formula has center $n-S$. For these zeros the true weight lies between $\ell_{c,\varepsilon}(U)/\lambda$ and $1$, where $\lambda=\ell_{c,\varepsilon}(i/2)\ge1$. The error from using weight one is at most $2(s+1)(1-\ell_{c,\varepsilon}(U)/\lambda)\sum_{\gamma<U}1/\gamma$.

For the middle range $[U,H]$ we split the ordinates into intervals. On $[a,b)$ we bound the weight by $\ell_{c,\varepsilon}(a)$ and use the reciprocal-sum upper bound

$$\sum_{a\le\gamma<b}\frac1\gamma\ \le\
\frac{\log^2(b/(2\pi))-\log^2(a/(2\pi))}{4\pi}
+5\frac{\log a}{a}.$$

We extend the last counting interval to $H+1$ to cover a possible zero at $H$. We use Proposition 3 twice for the numerator $n^\rho-1$, once at $n$ and once at $2$ since $2^{\operatorname{Re}\rho}\ge1$. The tail bound includes **both** factors $\log(3c)$ and $\log H$. Proposition 4 with $\alpha=0$ bounds the smoothing error, using $|\nu_c(0)|=I_1(c)/(2\sinh c)$ and $\mu_c(0+)=1/2$. An absolute allowance of four covers the constant and elementary remainder in Proposition 2 over these inputs. Intersecting several admissible parameter choices preserves the enclosure. [Parameters and outward rounding](zero_screen.py)

To pass from $\psi$ to $\theta$, we remove the prime powers. The square contribution lies between $s-1.95y$ and $s$. The remaining exponents contribute at most $\operatorname{bitlength}(n)n^{1/3}$ in total because $\theta(t)\le t$ in their range. The half-weight convention for $\psi(n)$ costs at most $L/2$ at the endpoint. These inequalities use Büthe's finite-range bounds for $\theta$. [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

Finally let $a=10^{19}$. Partial summation gives

$$
\pi(n)-\operatorname{li}(n)
=\frac{\theta(n)-n}{\log n}
+\pi(a)-\operatorname{li}(a)-\frac{\theta(a)-a}{\log a}
+\int_a^n\frac{\theta(t)-t}{t\log^2t}\,dt .
$$

Büthe bounds the terms at $a$. Johnston's Proposition 3.1 bounds the absolute value of the integral by $(\sqrt n-\sqrt a)/(4\pi)$ for every input here. The integer enclosures use outward-rounded Arb endpoints and an additional four-count margin. [Johnston, Proposition 3.1](https://link.springer.com/article/10.1007/s11139-022-00616-x)

## Checking the trigonometric sum

The short-table calculation evaluates each sine, cosine and summand directly with Arb. For the large table, the phase of each ordinate is put into one of $B=65{,}536$ bins using integer arithmetic. If $q$ is the ordinate in units of $10^{-9}$, the bin is obtained by flooring $qD/2^{80}$ modulo $B$, where $D=\lfloor B2^{80}L/(10^9\,2\pi)\rfloor$. The phase error is at most

$$L\,10^{-7} + (2\pi/B)(1+q_{\max}/2^{80}).$$

The tabulated sine values have absolute error less than $2/2^{30}$. Each reciprocal weight is rounded down in units of $2^{-40}$. The upper sums $B_1\ge\sum 1/\gamma$ and $B_2\ge\sum 1/\gamma^2$ use the lower bracket endpoint for every ordinate. The conversion from $2s\sum\sin(L\gamma)/\gamma$ to $S$ costs at most $sB_2+2B_1$, using $|1/\rho-1/(i\gamma)|\le1/(2\gamma^2)$. The code includes the phase, weight and ordinate errors before the final comparison. [Integer sum](large_zero_screen.py)

The 160-bit integer-sum run excluded 16 of the 48 triples. A fresh run with
192-bit arithmetic, 32,768 sine bins and an 88-bit phase coefficient excluded
the same 16. The two enclosures intersected for every triple.
[Second integer-sum run](large-independent.csv)

For each additional exclusion obtained with the large table, a second calculation evaluates all 2,001,052 summands directly in complex-paired real interval arithmetic. It also uses a finer partition in the middle range. [Direct verification](direct_check.py) · [Direct bounds](direct-intervals.csv)

## Reproduction

Use Python with python-flint 0.9.0. The table is about 14 MB compressed. The certificate and subsequent programs take an optional worker count. Run the commands in this directory.

~~~sh
curl -fLO https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros6.gz
python3 zero_screen.py --screen screen.json --zeros zeros-16385.csv --output short-rebuilt.csv
python3 certify_zeros.py --table zeros6.gz --output cert-rebuilt.json --workers 4
python3 large_zero_screen.py --table zeros6.gz --screen screen.json --certificate cert-rebuilt.json --output large-rebuilt.csv --workers 4
python3 large_zero_screen.py --table zeros6.gz --screen screen.json --certificate cert-rebuilt.json --bits 192 --bins 32768 --shift 88 --output second-large.csv --workers 4
python3 direct_check.py --table zeros6.gz --certificate cert-rebuilt.json --small short-rebuilt.csv --large large-rebuilt.csv --output direct-rebuilt.csv --workers 4
~~~

The SHA-256 of the compressed table is
$\mathtt{6acacb4707c429bf368f32823a8eef0e0737b6318d3e144c78975a4986d155da}$.
The scripts check this digest. [Short-table enclosures](explicit-intervals.csv) · [Large-table enclosures](large-intervals.csv)

Run `python3 check_candidates.py` to combine the intervals and exact counts
and compare the result to the published candidate table. Passing
`--primecount /path/to/primecount` repeats the additional exact counts with
each algorithm recorded for that argument.

Integrating the explicit formula before bounding the partial-summation term raises the interval exclusions to 19. [Derivation and direct checks](integrated-bound.md)

## The input ten billion

The initial calculation for $x=10^{10}$ left 29 possible integer roots of $\pi(x^4)=m^2$ after applying the following bounds. They are the consecutive integers from $10{,}477{,}543{,}294{,}581{,}430{,}768$ through $10{,}477{,}543{,}294{,}581{,}430{,}796$. The sharper logarithmic average below reduces this list to 27. The square question remains open here. At the smaller input $x=10^7$ the published value $\pi(10^{28})=157{,}589{,}269{,}275{,}973{,}410{,}412{,}739{,}598$ is $2\bmod 4$, which excludes a square there. [Kim Walisch and David Baugh's double-checked count](https://github.com/kimwalisch/primecount/blob/3933e97981319503b62d86cce3ebe8127fda0c21/doc/Records.md#a006880-records)

Put $t=10^{40}$, $M=1{,}132{,}491$, $h=27\sqrt t$ and $T=\lfloor 2t/h\rfloor$. Use the certified $K=2{,}001{,}052$ positive zero ordinates through $M$, together with their conjugates. By RH every nontrivial zero has $\rho=1/2+i\gamma$. Let $Z=\sum_{|\gamma|\le M}t^\rho/\rho$. The two implementations enclose this real sum using fixed-point sine weights and direct outward-rounded evaluations of every sine and cosine. Their shared zero brackets have disjoint Hardy sign changes and a certified zero count. [Zero certificate](zero-certificate.json) · [Verification of the Riemann hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

Write $N(v)$ for the number of positive ordinates through $v$. With $F(v)=v\log(v/(2\pi e))/(2\pi)+7/8$ and $d=0.28$, we have $|N(v)-F(v)|\le d\log v$ for $v\ge2\pi$. Partial summation against $v^{-1}$ on $(M,T]$ and $v^{-2}$ on $(T,\infty)$ bounds the signed-ordinate sums of $|\gamma|^{-1}$ and $|\gamma|^{-2}$ respectively by

$$
\begin{aligned}
B &= \frac{\log^2(T/(2\pi))-\log^2(M/(2\pi))}{2\pi}
     +2d\left(\frac{\log T}T+\frac{2\log M+1}M\right),\\
E &= \frac{\log(T/(2\pi))+1}{\pi T}
     +\frac{2d(2\log T+1/2)}{T^2}.
\end{aligned}
$$

Both sums include both signs. The main terms follow by integrating $F'(v)=\log(v/(2\pi))/(2\pi)$. The boundary values and the integral of $d\log v$ against the absolute derivative of the weight give the stated errors. [Lee and Nosal, equation (8)](https://arxiv.org/pdf/2312.05628#page=3)

Monotonicity puts $\psi(t)$ between its averages on $[t-h,t]$ and $[t,t+h]$. The average of the main term differs from $t$ by $h/2$. For a low zero the derivative of $v^\rho/\rho$ has modulus $v^{-1/2}$, so averaging changes each term by at most $h/(2\sqrt{t-h})$. The middle zeros cost at most $\sqrt{t+h}\,B$. For each high zero integrate first to obtain the bound $2(t+h)^{3/2}/(h\gamma^2)$. The constant and trivial-zero terms in the integrated formula cost less than three. This proves

$$
|\psi(t)-t+Z|
 \le h/2+Kh/\sqrt{t-h}+\sqrt{t+h}\,B+2(t+h)^{3/2}E/h+3.
$$

The normalized finite sums used in the code have numerator $t^\rho-1$. Adding the omitted $\sum_{|\gamma|\le M}1/\rho$ costs an interval $[0,1/4]$ by conjugate pairing and the previously checked reciprocal-square bound. [Integrated formula and the bound $1/4$](integrated-bound.md#bounding-the-primitive)

To pass to $\theta(t)$, the square prime powers contribute $\theta(\sqrt t)$. Use $|\theta(v)-v|\le D(v)=\sqrt v\log v(\log v-\log\log v)/(8\pi)$ for $v\ge2657$. The remaining prime powers contribute between zero and $t^{1/3}\log^2(t)/\log2$, since $\theta(v)\le v\log v$ for $v\ge2$. [Lee and Nosal, Theorem 1.2](https://arxiv.org/pdf/2312.05628#page=2)

Anchor partial summation at $a=10^{28}$ with the exact count above. This gives

$$
\pi(t)=\operatorname{li}(t)+\pi(a)-\operatorname{li}(a)
 +\frac{\theta(t)-t}{\log t}-\frac{\theta(a)-a}{\log a}
 +\int_a^t \frac{\theta(v)-v}{v\log^2v}\,dv.
$$

The anchor error has magnitude at most $D(a)/\log a$. For the integral write $G(v)=\int_a^v(\psi(w)-w)\,dw$. The integrated formula and the reciprocal-square bound give $|G(v)|\le(v^{3/2}+a^{3/2})/4+3(v-a)\le v^{3/2}$. With $w(v)=1/(v\log^2v)$, integration by parts bounds the $\psi$ integral by $(3+4/\log a)\sqrt t/\log^2a$. For $v\ge a$ one has $\psi(v)-\theta(v)\le3\sqrt v$. Indeed $\theta(\sqrt v)\le2\sqrt v$ by the explicit bound, and $\log^2 v/((\log 2)v^{1/6})$ decreases from a value below one at $a$. The correction from the higher powers is thus at most $6\sqrt t/\log^2a$. All bounds in the code use outward rounding.

The 192-bit integer-weight calculation and the 224-bit direct calculation give the same possible roots. The latter encloses the count between the following integers. [Reproducible calculation](ten_billion_input.py)

$$
109{,}778{,}913{,}489{,}828{,}302{,}523{,}663{,}306{,}251{,}776{,}978{,}972
\ \le\pi(10^{40})\le\
109{,}778{,}913{,}489{,}828{,}303{,}130{,}656{,}939{,}416{,}827{,}973{,}603.
$$

~~~sh
python3 ten_billion_input.py /path/to/zeros6.gz
python3 ten_billion_input.py /path/to/zeros6.gz --direct --bits 224
~~~

### A logarithmic average at ten billion

Two calculations with certified zero brackets up to height 44 million give **27** remaining roots for $\pi(10^{40})=m^2$. They are the consecutive integers from $10{,}477{,}543{,}294{,}581{,}430{,}769$ through $10{,}477{,}543{,}294{,}581{,}430{,}795$. The earlier 29-root enclosure is described above. The new calculation first rules out its smallest root using the additional brackets. The averaging estimate below also rules out its largest root. Both outcomes concern the specified input $x=10^{10}$. [Zero-bracket construction and error bounds](grid-bound.md) · [Calculation](ten_billion_input.py)

Use the signed sum through $V=44{,}000{,}000$. The published grid brackets 99,076,598 positive ordinates above the earlier cutoff and charges the full possible magnitude for the 2,296,704 others. The conjugate-pair constants converting $(t^\rho-1)/\rho$ to $t^\rho/\rho$ sum to a positive quantity less than $1/4$. The new step bounds the contribution of the uncomputed zeros beyond $V$. Put $T=\lfloor 2t/(27\sqrt t)\rfloor$ and $\delta=2/T$. Average $\psi(te^u)$ over each of $[-\delta,0]$ and $[0,\delta]$. Monotonicity puts $\psi(t)$ between those averages. Their main terms differ from $t$ by at most $t\delta e^\delta/2$, and the constant and trivial-zero terms cost less than three. Integrating the explicit formula multiplies each zero term by the corresponding average of $e^{u\rho}$. The resulting series is absolutely convergent. For a known zero the factor differs from 1 by at most $|\rho|\delta e^{\delta/2}/2$. Under RH the total error from these factors is at most $N(V)\sqrt t\,\delta e^{\delta/2}$. [Integrated explicit formula](integrated-bound.md#bounding-the-primitive) · [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

For an unknown zero, $|e^{\pm\delta\rho}-1|\le2|\sin(\gamma/T)|+(e^{\delta/2}-1)$. After division by $\delta|\rho|^2$ its contribution in units of $\sqrt t$ is at most

$$
\frac{T|\sin(\gamma/T)|}{\gamma^2}+\frac{e^{\delta/2}}{2\gamma^2}.
$$

Apply the reciprocal-square bound above to the second term. For the first, the earlier majorant $\min(1/|\gamma|,T/\gamma^2)$ gives $B(V,T)+T E(T)$. Subtract a certified lower bound on its excess. In a cell $aT<\gamma\le bT$ with $1/16\le a<b\le1$, the saving per positive ordinate is at least $(a-\sin a)/(Tb^2)$ since $z-\sin z$ increases on that interval. For $1\le a<b$ the lower bound is $\max(0,1-|\sin((a+b)/2)|-(b-a)/2)/(Tb^2)$ by the Lipschitz bound for sine. Each cell contains at least $\max(0,F(bT)-F(aT)-0.28(\log(aT)+\log(bT)))$ positive ordinates. Double the sum of these savings to include the conjugates. The cells cover $[1/16,128]$ in the variable $\gamma/T$. Every zero outside the cells keeps its original allowance. All lower and upper bounds are evaluated with Arb.

The 192-bit run used 64 cells per unit and the 224-bit run used 128. They used different sine tables for the additional ordinates, and independently evaluated the low-ordinate sum. The second enclosure is

$$
109{,}778{,}913{,}489{,}828{,}302{,}543{,}747{,}043{,}369{,}093{,}853{,}212
\ \le\pi(10^{40})\le\
109{,}778{,}913{,}489{,}828{,}303{,}110{,}573{,}353{,}482{,}359{,}918{,}563 .
$$

It has integer width $566{,}826{,}310{,}113{,}266{,}065{,}351<2^{69}$. An independently computed residue modulo $2^{69}$ would thus recover the exact count. Even the single residue modulo 79 would leave at most one candidate root. The 27 roots occupy the residues 40 through 66, and no two of those residues are equal up to sign modulo 79. Their squares are distinct. Of the 79 possible count residues, 52 therefore rule out a square immediately. A specific analytic target also suffices. For $s=\sqrt t/\log t$, Arb places $\operatorname{li}(t)$ more than $9.22s$ above $10{,}477{,}543{,}294{,}581{,}430{,}782^2$ and more than $10.07s$ below the next square. Consequently a proof of $-9s\le\pi(t)-\operatorname{li}(t)\le10s$ at this one value of $t$ would exclude all 27 candidates. Establishing that inequality remains open here.

A triangular average subsequently excluded the square with root ending in 769, leaving 26 possible roots. It also gives a quantitative limit on further improvements obtained by changing the window and bounding each unknown zero separately. [Triangular average and method limit](triangular-window.md)

Planat and Solé published a numerical approximation at this same argument in 2015. As a calibration, the first eighteen digits they display for $\pi(10^{28})$ end in 3411. The later exact count has those digits ending in 3410. Their approximation at $10^{40}$ supplies no certified error interval strong enough to decide the square question. [Planat and Solé, §3](https://nntdm.net/papers/nntdm-21/NNTDM-21-3-38-44.pdf#page=4) · [Double-checked value at $10^{28}$](https://github.com/kimwalisch/primecount/blob/3933e97981319503b62d86cce3ebe8127fda0c21/doc/Records.md#a006880-records)

There is also a bounded test for a single negative Legendre symbol. Set $n=\pi(t)$ and $Q=8n$. A nonsquare $n$ defines a proper kernel in $(\mathbf Z/Q\mathbf Z)^\times$ as above. Lamzouri, Li and Soundararajan's Theorem 1.1 bounds the least prime outside that kernel and coprime to $Q$ by $(\log Q+B(Q))^2$. The product of the primes through 103 exceeds the upper bound for $Q$, so $\omega(Q)\le26$. The summand $\log p/(p-1)$ decreases with $p$. Its sum over prime divisors of $Q$ is thus at most the sum through 101, which is below 4.162. Using the full outward-rounded endpoint bounds in their definitions gives $A(Q)>3.2312$, $B(Q)<17.2527$ and $(\log Q+B(Q))^2<11432.657$. Thus if $\pi(10^{40})$ is a nonsquare, there exists an odd prime $p\le11{,}432$ at which its actual residue is a quadratic nonresidue. The count residues themselves remain unknown here. This application uses GRH for Dirichlet $L$-functions. [Theorem 1.1](https://arxiv.org/pdf/1309.3595#page=2) · [GRH verification](https://math.mit.edu/~drew/shortgrh/) · [Character and general bound](pair-count.md#square-classes-and-prime-moduli)

After reconstructing the five consecutive certificate directories and the shared library as in the grid verification, run the following commands. [Grid reproduction](grid-bound.md#reproduction)

~~~sh
set -- work/band5/certificate.json work/band16/certificate.json work/band32/certificate.json work/band44lo/certificate.json work/band44hi/certificate.json
python3 ten_billion_input.py work/zeros6.gz --window-bins 64 --certificates "$@" --library ./grid_signs.so --workers 2
python3 ten_billion_input.py work/zeros6.gz --window-bins 128 --direct --bits 224 --bin-bits 13 --certificates "$@" --library ./grid_signs.so
~~~
