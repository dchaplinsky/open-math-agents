# Prime counts at fourth powers through input 56,234

Among the 34,205 integers $22{,}030\le x\le56{,}234$, exactly 4,485 survive the three analytic tests below. At each surviving input there is just one possible square. Exact prime counts exclude 586 of those 4,485. The convergent zero-sum difference gives 46 further exclusions among inputs without recorded exact counts. Together with the earlier exhaustive interval this excludes **every integer input from 2 through 25,473** and **every positive root through 103,179,586**. The first input still open in this ledger is 25,474. The unrestricted equation remains open. [Earlier interval](polynomial-inputs.md#finite-exclusions) · [Candidate list](power-window-candidates.csv) · [Direct counts](power-window-exact.csv)

## Removing the prime powers

For $n=x^4$ let $J(n)=\sum_{k\ge1}\pi(\lfloor n^{1/k}\rfloor)/k$. Subtracting the terms with $k\ge2$ gives $\pi(n)$ exactly. The $k=2$ term uses $\pi(x^2)$. For every $k\ge3$ the integer root is at most 2,154,434. Büthe's Table 2 supplies two-sided bounds on $(\operatorname{li}(n)-J(n))\log(n)/\sqrt n$ in successive dyadic intervals. Intersecting these with his bounds (1.9) and (1.10) reduces 5,406 candidates to 4,727. An additional two units on each side cover either usual convention for the logarithmic integral. [Büthe, Theorem 2 and Table 2](https://arxiv.org/pdf/1511.02032#page=16) · [Computation](prime_power_windows.py)

## Using the bounds for the Chebyshev function

Write $L=\log t$, $\psi(t)=\sum_{p^j\le t}\log p$, and use $\mathrm{Ei}(L)$ for the logarithmic integral. For $10^6\le t\le10^{19}$ we obtain the following estimate.

$$\left|J(t)-\mathrm{Ei}(L)-\frac{\psi(t)-t}{L}\right|\le150+\frac{\sqrt t}{3L^2}.$$

Let $a=10^6$ and call the expression between the absolute-value signs $D(t)$. Partial summation gives $D(t)=D(a)+\int_a^t(\psi(u)-u)/(u\log^2 u)\,du$, including endpoints that are prime powers. Bounds (1.5) and (1.8) of Büthe give $|D(a)|<144$, allowing two units for the choice of logarithmic integral. [Büthe, Theorem 2 and Lemma 2](https://arxiv.org/pdf/1511.02032#page=2)

The sum of $1/\gamma^2$ over all signed nontrivial zeta-zero ordinates is less than $1/20$. To check the constant, start at $u=14$ with $N(14)=0$, where $N$ counts positive ordinates with multiplicities. Repeatedly take $v=\min(2048,u+\max(1,\lfloor u/100\rfloor))$. Each step contributes at most $2(N(v)-N(u))/u^2$. FLINT certifies $N$ at all endpoints, with $N(2048)=1561$. From $N(t)\le t\log t/(2\pi)$ for $t>15$, partial summation bounds the residual sum by $2(\log 2048+1)/(2048\pi)$. The total upper bound is less than 0.048554. [Dudek, equation (6)](https://arxiv.org/pdf/1402.6417#page=4) · [Interval check](prime_power_windows.py)

Set $H=3\cdot10^{12}$ and $k=(\log H+1)/(\pi H)$. In the integrated explicit formula the zero terms at $u$ are $u^{1+\rho}/(\rho(1+\rho))$. For $|\gamma|\le H$ the verified real part is $1/2$. For the other zeros pair the real parts $\beta,1-\beta$ at the same ordinate, use $u^\beta+u^{1-\beta}\le u+1$, and apply the same tail bound at $H$. The linear term from $\log(2\pi)$ costs less than $2(t-a)$, and the trivial-zero integral costs less than one for $a\ge10^6$, since $-\log(1-u^{-2})\le2u^{-2}$. Consequently

$$\left|\int_a^t(\psi(u)-u)\,du\right|\le B(t)+B(a),\qquad B(u)=u^{3/2}/20+ku^2+(2+k)u+1.$$

On the stated interval $B(u)/u^{3/2}\le1/20+k\sqrt{10^{19}}+(2+k)/\sqrt a+a^{-3/2}<1/15$. [Integrated explicit formula](https://arxiv.org/pdf/1402.6417#page=3) · [Platt–Trudgian verification up to $H$](https://arxiv.org/abs/2004.09765) · [Derivation with the endpoint terms](integrated-bound.md#bounding-the-primitive)

Set $w(u)=1/(u\log^2u)$ and $g(u)=\sqrt u/\log^2u$. Integrating by parts, using $-w'(u)>0$, bounds $|D(t)-D(a)|$ by $B(t)w(t)+B(a)w(a)+\int_a^t B(u)(-w'(u))\,du$. Here $B(a)w(a)<1$. Also $u^{3/2}(-w'(u))/g'(u)=(1+2/\log u)/(1/2-2/\log u)<10/3$ since $\log u>13$. The resulting bound is $1+(1+10/3)g(t)/15$, which proves the displayed estimate. Inserting the dyadic bounds on $(t-\psi(t))/\sqrt t$ from Büthe's Table 1 and subtracting the exact prime-power correction leaves 4,485 inputs. [Büthe, Table 1](https://arxiv.org/pdf/1511.02032#page=14)

## What the two large prime-square candidates would imply

The same partial summation gives a direct criterion for the [two large composite prime-power candidates through one trillion](power-output-roots.md#all-composite-prime-power-roots-through-one-trillion). Write $W=(\psi(t)-t)/\sqrt t$ at $t=x^4$. At $x=629{,}734$, the proposed value $\pi(t)=234{,}067^4$ forces $1.2492<W<1.3121$. It also forces $\pi(t)>\mathrm{Ei}(\log t)$ since the proposed count exceeds the integral by more than $0.23\sqrt t/\log t$. At $x=2{,}503{,}191$, the proposed value $\pi(t)=907{,}397^4$ forces $-17.026<W<-16.2734$. The parity computation now excludes the first target. The second remains open. [Parity result](power-output-roots.md#all-composite-prime-power-roots-through-one-trillion) [Two-precision verification](candidate_chebyshev.py)

For the extension of $D(t)$ beyond $10^{19}$, use the unconditional count of zero ordinates with $|N(u)-u\log(u/(2\pi e))/(2\pi)-7/8|\le d\log u$, where $d=0.28$. Partial summation over the two signs gives $\sum_{|\gamma|>H}\gamma^{-2}\le (\log(H/(2\pi))+1)/(\pi H)+2d(2\log H+1/2)/H^2$. Use half this upper bound for $k$ in the primitive and set $A=1/20+(2+k)/\sqrt a+a^{-3/2}$. Then $B(u)\le A u^{3/2}+ku^2$ for every $u\ge a$ and $B(a)w(a)<1$. For the $u^2$ term, divide $u^2(-w'(u))$ by the derivative of $u/\log^2u$. The ratio $(1+2/\log u)/(1-2/\log u)$ is less than $15/11$. The earlier integration by parts now yields

$$|D(t)|\le145+\frac{(13/3)A\sqrt t+(26/11)kt}{\log^2t}.$$

At either target, write $C=J(t)-\pi(t)$. Büthe's bounds at $q=\sqrt t$ give the square term $\pi(q)/2$ in $C$. All other terms are positive and total at most $\sum_{j=3}^{\lfloor\log_2t\rfloor}t^{1/j}/j$. Substituting these into $W=(\pi(t)+C-\mathrm{Ei}(\log t)-D(t))\log(t)/\sqrt t$ gives the stated intervals. Every prime-count bound used in the correction is evaluated at $q<10^{19}$. [Lee and Nosal, equation (8)](https://arxiv.org/pdf/2312.05628#page=3) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

At ten billion and at these two inputs, subtracting two explicit formulas gives much narrower necessary intervals for the Chebyshev deviation. [Convergent difference of zero sums](psi-targets.md)

## Subtracting the explicit formulas on the finite band

A fourth analytic test excludes another 46 of the 4,485 candidate squares, leaving **4,439**. This calculation uses the verified zero height $H=3\cdot10^{12}$. At a candidate put $t=x^4$, $L=\log t$, $s=\sqrt t$, $C=J(t)-\pi(t)$ and $K=D(t)L/s$. The proposed square forces $W=(m^2+C-\operatorname{Ei}(L))L/s-K$, while Büthe's Table 1 bounds the actual $W=(\psi(t)-t)/s$. Disjoint intervals exclude the square. [Exact conversion](psi-targets.md#subtracting-two-explicit-formulas) · [Büthe, Table 1](https://arxiv.org/pdf/1511.02032#page=14)

Let $B(V)$ be the explicit two-sided bound for $\sum_{|\gamma|>V}\gamma^{-2}$ used above. Below $H$ every zero has real part $1/2$. Above $H$ the functional equation pairs zeros at the same ordinate with real parts $\beta$ and $1-\beta$, giving $t^\beta+t^{1-\beta}\le t+1$. The error in $K$ after the zeros through $V\le H$ are retained is therefore at most

$$
\frac1L\left(B(V)+\frac{t+1}{2s}B(H)\right)
$$

plus the error from evaluating the retained terms. If no zeros are retained, $1/20$ replaces $B(V)$. This coarse enclosure rules out 41 squares immediately. For 12 inputs the necessary interval crosses an endpoint of Büthe's bound. Summing the first 1,561 positive zeros, through height 2,048, rules out five more at inputs 38,444, 38,691, 45,630, 47,494 and 52,654. The small elementary terms and the remainder of each inverse-power expansion use the bounds in the conversion proof. Both runs compare the required intervals against every recorded exact count in the original candidate list. [All 46 exclusions](refined-power-exclusions.csv) · [Two implementations](refined_power_windows.py)

## Exact counts and independent checks

The candidate lists agree entry for entry at 128 and 256 bits. The first run uses libprimecount for $\pi(x^2)$, integer roots from FLINT, and a sum of Arb intervals. The second uses a segmented odd-integer sieve for every $\pi(x^2)$, bisection for each integer root, and one exact rational sum for the correction. The two runs use independent implementations of the starting prime-count bound. Both compute the same integer endpoints and the same possible square at each input. [Verifier](prime_power_windows.py) · [Prime-counting algorithms](https://github.com/kimwalisch/primecount)

The exact-count ledger contains 545 Gourdon counts, including 7 independent Deleglise–Rivat checks. All recorded counts in this range lie in every applicable enclosure. The verifier also visits every integer starting at two and checks the direct count or the interval that excludes its square. At the first unresolved input $x=25{,}474$ the lower bound is 10,646,027,150,370,044, strictly above $103{,}179{,}586^2$. The only possible square there has root 103,179,587. Since prime counting is nondecreasing, every positive root through 103,179,586 is excluded at every input. Across this band 3,853 candidates remain. The closest recorded candidate has $x=46{,}559$ and $\pi(x^4)-334{,}613{,}798^2=-3{,}386$. Gourdon and Deleglise–Rivat agree on this count. [Direct prime counts](power-window-exact.csv) · [Exhaustive boundary check](power_window_counts.py)

The following commands reproduce the complete lists using python-flint 0.9.0. Use the `--library` argument with the path to `libprimecount.so.9.1` and its dependencies on the library search path to replay the other sieve. The exact-count verifier accepts `--gourdon` and `--deleglise-rivat` with paths to the respective executables for optional fresh counts.

~~~sh
python3 prime_power_windows.py --bits 256
python3 prime_power_windows.py --bits 128 --library /path/to/libprimecount.so.9.1
python3 power_window_counts.py
python3 candidate_chebyshev.py
~~~
