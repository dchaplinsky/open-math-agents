# Perfect powers as output roots

If $m$ is a perfect power, how often can a fourth power have exactly $m^2$ primes below it? Among $1\le m\le M$, there are at most

$$ O\!\left(M^{1/3}(\log M)^{-1/4}\right) $$

such roots as $M\to\infty$. The bound even counts roots surviving the two-sided Schoenfeld estimate at some integer input. Every sufficiently large triple $n^3,(n+1)^3,(n+2)^3$ contains a root excluded at all inputs. These are statements about the **output** $m$. Perfect powers on the input side satisfy a different theorem. [Input-side result](polynomial-inputs.md) · [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

## Inverting the prime-count bound

Fix $j=2$ or $3$ and set $m=n^j$. Define $W_j(n)$ as the unique real number $w>1$ solving $\operatorname{li}(w^4)=n^{2j}$. Its defining function is strictly increasing on $w>1$ and unbounded. If $m^2$ is in the Schoenfeld interval at $x^4$, then

$$
 |\operatorname{li}(x^4)-m^2|\le\frac{x^2\log(x^4)}{8\pi},
 \qquad |x-W_j(n)|\ll \frac{\log^2 x}{x}.
$$

Indeed $\operatorname{li}(x^4)\sim x^4/(4\log x)$, and the first inequality implies $W_j(n)\sim x$ by inversion of this increasing equivalent. The derivative of $\operatorname{li}(y^4)$ is $y^3/\log y$. Applying the mean value theorem between $x$ and $W_j(n)$ gives the second inequality. Thus on $Y\le n\le3Y$, with $L=\log Y$, the existence of any input requires

$$ \|W_j(n)\|\le\delta_j,\qquad
 \delta_j=C_jY^{-j/2}L^{7/4}, $$

where $\|u\|$ denotes distance to the nearest integer and $C_j$ is fixed.

To compute the curvature, write $u=\log n$, $v=4\log W_j(n)$, and $b(v)=v e^{-v}\operatorname{Ei}(v)$. The defining equation gives

$$
v=2ju+\log v-\log b(v),\qquad
W_j(n)=n^{j/2} A_j(u),\qquad A_j(u)=(v/b(v))^{1/4}.
$$

The expansion $b(v)=1+1/v+O(v^{-2})$ differentiates to fixed order by the differential equation for $e^{-v}\operatorname{Ei}(v)$. Thus $v=2ju+O(\log u)$, $v'=2j+O(1/u)$, $v''=O(1/u^2)$, and
$A_j\sim(2ju)^{1/4}$, $A_j'\sim (2j)^{1/4}u^{-3/4}/4$, $A_j''=O_j(u^{-7/4})$.
For $j=2$ the second derivative of $n A_2(\log n)$ is $(A_2'+A_2'')/n$.
For $j=3$ the second derivative is $n^{-1/2}(3A_3/4+2A_3'+A_3'')$. In particular both curvatures are positive, with orders

$$ W_2''(n)\asymp\lambda_2=Y^{-1}L^{-3/4},
 \qquad W_3''(n)\asymp\lambda_3=Y^{-1/2}L^{1/4}. $$

These estimates also justify the size $x\asymp Y^{j/2}L^{1/4}$ used in the distance bound.

## Counting surviving roots

The second-derivative test at integer frequency $h\ge1$ bounds the absolute normalized exponential sum on $Y<n\le2Y$ by $O(\sqrt{h\lambda_j}+Y^{-1}/\sqrt{h\lambda_j})$. The Erdős–Turán inequality with $H=\lfloor\lambda_j^{-1/3}\rfloor$ gives discrepancy

$$ D_j\ll \lambda_j^{1/3}+Y^{-1}\lambda_j^{-1/2}. $$

Indeed the first frequency contributions sum to $O(\sqrt{H\lambda_j})$ with weights $1/h$, and the second ones sum absolutely after extracting $Y^{-1}\lambda_j^{-1/2}$. The count of parameters in the arc of radius $\delta_j$ is $O(Y(\delta_j+D_j))$. For $j=2$ this gives $O(Y^{2/3}L^{-1/4})$. For $j=3$ it gives $O(Y^{5/6}L^{1/12})$. Summing dyadically, square output roots up to $M$ contribute $O(M^{1/3}(\log M)^{-1/4})$, and cubes contribute $O(M^{5/18}(\log M)^{1/12})$. The total number of powers of exponents $4$ through $\log_2 M$ is $O(M^{1/4}\log M)$. This proves the claimed total for perfect-power roots. [Van der Corput second-derivative test, §3.1](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán inequality, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

## Three candidate roots cannot be too close

Take parameters $n,n+h,n+h+k$ in $[Y,3Y]$, with $h,k$ positive integers. If all three survive, choose the respective integer inputs within $\delta_j$ of their $W_j$ values. Interpolation gives

$$
Q=k W_j(n)-(h+k) W_j(n+h)+h W_j(n+h+k)
  =\tfrac12 hk(h+k)W_j''(\xi)
$$

for an intermediate $\xi$. The corresponding linear combination of the integer inputs differs from $Q$ by at most $2(h+k)\delta_j$. If $hk>C\delta_j/\lambda_j$ and $hk(h+k)<c/\lambda_j$, with $C$ sufficiently large and $c>0$ sufficiently small, then $0<Q<1/2$ and the error is strictly smaller than $Q$. No integer is that close to $Q$, giving a contradiction. [Lean proof of the local three-integer inequality](SquareError.lean)

For equal steps $k=h$, divide the combination and its error bound by $h$. The combination of integer inputs remains an integer, the resulting second difference is $h^2W_j^{\prime\prime}(\xi)$, and its error is at most $4\delta_j$. It suffices that $h^2>C\delta_j/\lambda_j$ and $h^2<c/\lambda_j$. For square roots $m=n^2$, this forbids every three-term parameter progression with step in the range $C' L^{5/4}\le h\le c'Y^{1/2}L^{3/8}$ on sufficiently large blocks. For cubic roots $m=n^3$, it forbids every progression with $1\le h\le c'Y^{1/4}L^{-1/8}$ because $\delta_3/\lambda_3=O(Y^{-1}L^{3/2})\to0$. In particular the three consecutive cubic output roots in the introduction can never all occur past a fixed threshold.

## Explicit high powers

The finite calculation takes all $m=b^e$ with $2\le b,e\le512$, together with $m=2^e,10^e$ for $1\le e\le10{,}000$. For small roots it uses the full contiguous root exclusion. For each larger root it locates an integer $u$ for which the upper Schoenfeld bound at $u^4$ is strictly less than $m^2$, and the lower bound at $(u+1)^4$ is strictly greater. Since $\pi(x^4)$ is nondecreasing, these strict comparisons exclude every integer input, even for the largest roots. Both endpoints are verified from interval arithmetic after they are proposed. [Finite root cutoff](polynomial-inputs.md#finite-exclusions) · [Lean deduction](PrimeRatio.lean) · [Exact bracket digest](power-output-certificate.json)

The 270,115 distinct roots comprise 1,051 from the finite prefix and 269,064 strict brackets. Two runs located the crossing independently in $\log(u^4)$ and in $u$, at different Arb precisions, and obtained the same hash of the ordered pairs $(m,u)$. The output root $m=10^{10}$ in this calculation differs from the input $x=10^{10}$, where 26 possible roots remain. [Verifier](power_output_roots.py) · [Individual input](triangular-window.md)

The published primes at indices $10^{2k}$ give a separate check for all $1\le k\le12$. For example, the $10^{24}$th prime is $58{,}310{,}039{,}994{,}836{,}584{,}070{,}534{,}263$ and the next prime is 58 larger. Both lie strictly between $2{,}763{,}349^4$ and $2{,}763{,}350^4$. Thus no fourth power can have exactly $10^{24}$ primes below it. The optional indexed-prime table check verifies all twelve gaps with integer fourth roots and primality tests. [Published indexed primes A006988](https://oeis.org/A006988/b006988.txt) · [Record computation](https://github.com/kimwalisch/primecount/blob/master/doc/Records.md)

~~~sh
python3 power_output_roots.py
python3 power_output_roots.py --independent
~~~

## All composite prime-power roots through one trillion

Write $m=p^e$ with $p$ prime and $e\ge2$. There are 80,070 such roots through $10^{12}$. The previous prime-power certificate excludes all 1,404 through $10^8$. For the other 78,666 roots, two independent implementations produced the same lower integer neighbors for the crossing $\operatorname{li}(u^4)=m^2$. The upper count at $u$ and the lower count at $u+1$ exclude the root whenever they straddle $m^2$ strictly. For the exceptions, strict bounds at $u-1$ and $u+2$ restrict possible inputs to $u,u+1$. All fourth powers used in these comparisons lie in Johnston's unconditional range $2{,}657\le N\le1.101\cdot10^{26}$. The verifier checks the range at every endpoint and widens both bounds by two units to cover either convention for the logarithmic integral. Six root/input pairs survive this estimate. Büthe's one-sided bound removes $(226{,}592{,}809,38{,}130)$. [Johnston, Corollary 3.3](https://doi.org/10.1007/s11139-022-00616-x) · [Earlier certificate](prime-power-roots.md) · [Enumeration and neighbor checks](composite_output_roots.py) · [Certificate](composite-output-certificate.json)

Three of the five remaining inputs have the following exact counts from Gourdon 9.1. The last column subtracts the required square from the actual count.

| Output root $m$ | Input $x$ | $\pi(x^4)$ | Difference |
| ---: | ---: | ---: | ---: |
| $29{,}287^2$ | 75,385 | 735,697,950,458,167,308 | −4,529,232,853 |
| $31{,}223^2$ | 80,488 | 950,382,687,824,728,679 | +831,447,238 |
| $47{,}041^2$ | 122,400 | 4,896,730,252,149,631,810 | −12,784,341,951 |

The independently computed prime-count parities at these three inputs are 0, 1, and 0, respectively, in agreement with the exact counts. [Parity computation](prime-parity.md)

At $x=629{,}734$ the direct factor-pair sum gives even parity for $\pi(x^4)$. A second execution divides the two summations into sixteen disjoint parts and produces the same parity. At the 30 distinct integer roots used to remove higher prime powers, Gourdon and Deleglise–Rivat agree on all prime counts and the recursive parity routine agrees on every low bit. The 76 higher-power correction terms sum to 15,455,690,736. The proposed value $234{,}067^4$ is odd, so it is excluded. This determines the fate of that proposed root. For arbitrary roots at this input, the analytic interval originally allowed 15 consecutive roots from 54,787,360,482 through 54,787,360,496. The parity leaves the eight even roots in that interval. [Parity computation and partition identity](prime-parity.md) · [Recorded component bits](composite-output-certificate.json)

A tighter interval together with parity leaves exactly four candidate even roots at 629,734, ending in 486, 488, 490 and 492. At 2,503,191 the corresponding interval contains eleven integers before the parity test. [Two-precision verification](reduced-slopes.md#two-larger-inputs)

At $x=2{,}503{,}191$ a partition of the exact divisor sum into 32 disjoint pieces gives 21 ones and 11 zeros. Their XOR is one. The 84 corrections for higher prime powers use 32 distinct integer endpoints. Gourdon 9.1 and Deleglise–Rivat 7.10 agree on every correction, the recursive parity routine agrees on each low bit, and the unweighted sum is 220,432,632,477. The six remaining candidate roots end in 605, 607, 609, 611, 613 and 615. This retains $907{,}397^2$. [Partition formula](prime-parity.md) · [Component bits and correction terms](composite-output-certificate.json)

Among all 80,070 composite prime powers through $10^{12}$ only $m=907{,}397^2=823{,}369{,}315{,}609$ at $x=2{,}503{,}191$ remains. **Every composite prime-power root through 823,369,315,608 is excluded at every input**, as is every $p^e\le10^{12}$ with $e\ge3$. The earlier unequal-count certificate gives the same exclusions for $\pi(x^4)\pi(y^4)=m^4$ with arbitrary positive inputs. For the surviving root both inputs would have to equal $2{,}503{,}191$. Its proposed count would require $-17.026<(\psi(x^4)-x^4)/x^2<-16.2734$. For equal inputs a larger certificate covers all 152,043,591 composite prime powers through $10^{19}$ and leaves six prime squares. [Six possible input/base pairs](fourth-lattice.md) · [Exclusion at 400,312,915](shifted-chebyshev.md) [Unequal-count theorem](prime-power-roots.md#unequal-counts-through-one-trillion) · [Chebyshev criterion](power-windows.md#what-the-two-large-prime-square-candidates-would-imply)

~~~sh
python3 composite_output_roots.py
python3 composite_output_roots.py --independent
~~~
