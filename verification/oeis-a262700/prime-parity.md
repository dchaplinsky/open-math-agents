# Computing prime-count parity at fourth powers

For $x=19{,}005$ the proven enclosure of $\pi(x^4)$ contains only the square $58{,}300{,}246^2$. The computation below gives an odd count. For $x=19{,}011$ the only candidate is $58{,}336{,}103^2$ and the count is even. Each parity calculation therefore decides the square question at its input. The calculation uses divisor sums and a small prime sieve. Exact prime counts provide independent checks. [Sample evaluations](diagonal-parity-samples.csv) · [C++ implementation](quartic_parity.cpp) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

The sample ledger contains six cases in the band beginning at 19,003, all sixteen analytic candidates from 55,001 through 55,080, and two published reference counts. Across the two bands, parity alone rejects the sole candidate at 19,005, 19,011, 55,047, 55,061, 55,065 and 55,072. [Independent evaluations](diagonal-parity-samples.csv) · [Verification of the two bands](README.md#square-counts-through-input-21001)

## Counting prime powers with coprime pairs

Write $Q(N)=\#\{p^e\le N:p\text{ prime},\ e\ge1\}$. For $n\ge2$ an ordered factorization $ab=n$ with $\gcd(a,b)=1$ assigns the full power of each prime dividing $n$ to exactly one side. There are $2^{\omega(n)}$ assignments. Interchanging $a,b$ pairs them with no fixed point, so exactly $w(n)=2^{\omega(n)-1}$ have $a<b$. This number is odd precisely when $n$ is a prime power. Lean verifies the count, the parity identity, the squarefree common-divisor test below and the earlier four-moment identity modulo 256 with $w(n)$ defined as an actual count. [Lean proof](CoprimePairs.lean) · [Higher-bit formulas](prime-count-bits.md)

Let $T(u)=\#\{(a,b):1\le a<b,\ ab\le u\}$ and $A(v)=\sum_{d\le v}\mu^2(d)$, where $\mu^2$ indicates squarefree integers. The number of squarefree common divisors of $a,b$ is $2^{\omega(\gcd(a,b))}$. Its parity is the indicator of coprimality. Summing over these divisors and dividing both factors by $d$ gives

$$
Q(N)\equiv\sum_{d\le\sqrt N}\mu^2(d)T(\lfloor N/d^2\rfloor)\pmod2.
$$

Every prime power has a unique prime base and exponent. Subtracting $\sum_{2\le e\le\lfloor\log_2N\rfloor}\pi(\lfloor N^{1/e}\rfloor)$ gives $\pi(N)$. The program computes these smaller parities recursively. Related prime-count parity reductions use the divisor summatory function and the Möbius function. [D. H. J. Polymath, `2](https://terrytao.wordpress.com/wp-content/uploads/2011/02/polymath.pdf#page=6) · [Ernie Croot's parity reduction](https://ecroot.math.gatech.edu/squarerootbarrier.pdf)

## Evaluating the sum

Choose $Y\asymp N^{2/7}$, $K=\lfloor N/(Y+1)^2\rfloor$ and $x_j=\lfloor\sqrt{N/j}\rfloor$. For $c(j)=\lfloor\tau(j)/2\rfloor$, the number of strict factor pairs at $j$, the tail at $d>Y$ equals

$$
\sum_{1\le j\le K} c(j)\bigl(A(x_j)-A(Y)\bigr).
$$

For each pair with product $j$, the allowed common divisors after scaling run from $Y+1$ to $x_j$. This also accounts for perfect-square $j$, whose equal pair is omitted by the floor. A segmented factor sieve gives $\tau(j)\bmod4$ and hence $c(j)\bmod2$.

For the head at $d\le Y$, let $r=\lfloor\sqrt u\rfloor$. Then $T(u)=\sum_{a=1}^r\lfloor u/a\rfloor-r(r+1)/2$. The program computes this parity in $\widetilde O(u^{1/3})$ operations. Here and below $\widetilde O$ suppresses factors polynomial in $\log(2N)$. A different geometric algorithm for the full divisor sum is due to Sladkey. [Sladkey's divisor-sum algorithm](https://arxiv.org/abs/1206.3369)

Take $R=\lfloor u^{1/3}\rfloor+1$ and process denominators $b-t$ in descending blocks, $0\le t<h=\lfloor(b+1)/(R+1)\rfloor$. When $h\le48$, at most $49(R+1)$ denominators remain and direct division suffices. For a larger block take the last continued-fraction convergent $p/q$ of $u/b^2$ satisfying $q\le h$. Either it is exact or its successor has denominator larger than $h$, so $|qu/b^2-p|\le1/h$. With $c=\lfloor qu/b\rfloor$ we have

$$
q\,u/(b-t)-(c+pt)
=(qu/b-c)+(qu/b^2-p)t+\frac{qut^2}{b^2(b-t)}\in(-1,3).
$$

The last term is less than one because $u<R^3$, $q\le h$, $t<h$, and $Rh\le b-h+1\le b-t$. The baseline sum of $\lfloor(c+pt)/q\rfloor$ follows from the Euclidean floor-sum algorithm. Only integral points with $j=qy-(c+pt)\in\{0,1,2\}$ can change that baseline. For fixed $j$, coprimality of $p,q$ gives a single progression $t=t_0+qi,\ y=y_0+pi$. The product $(b-t)y$ is concave in $i$. Two binary searches about its maximum count the points where it exceeds $u$. At level zero remove invalid baseline points, and at levels one and two add valid points. There are $O(R\log(2u))$ blocks, since $h\gg b/R$ until direct division takes over. Each block needs polylogarithmic work.

## Work and storage

The head costs $\widetilde O(N^{1/3}\sum_{d\le Y}d^{-2/3})=\widetilde O(N^{3/7})$. Use segments of length $B\asymp N^{3/14}$ with enough initial primes to cover $\sqrt K$. The sieve of the $K$ divisor counts costs $\widetilde O(K+(K/B)\sqrt K)=\widetilde O(N^{3/7})$. The squarefree sieve for the head fits within the same bounds.

For $Z\asymp N^{12/35}$, process prefix queries $x_j\le Z$ in decreasing order. Start from $A(Z)\bmod2$ and scan downward in segments, crossing each index at most once. This costs $\widetilde O(Z+(Z/B)\sqrt Z)$, within the time bound. Compute larger prefixes and the starting value from the ordinary squarefree identity $A(v)=\sum_{d\le\sqrt v}\mu(d)\lfloor v/d^2\rfloor$. Modulo two, $\mu(d)$ equals $\mu^2(d)$. Split at $u=\lfloor v^{1/3}\rfloor$. After the first $u$ terms, the rest is

$$
\sum_{\ell\le v/(u+1)^2}\bigl(A(\lfloor\sqrt{v/\ell}\rfloor)-A(u)\bigr)\pmod2.
$$

All $u\le N^{1/6}$ have table values. Ignoring recursive prefix calls above $B$, the work for $x_j>Z$ is $O(\sum_{j\le N/Z^2}(N/j)^{1/6})=O(N/Z^{5/3})=O(N^{3/7})$. Each remaining call at $w=\lfloor\sqrt{x_j/\ell}\rfloor>B$ costs $O(w^{1/3})$ operations because its own prefix arguments are at most $N^{1/8}\le B$. For fixed $v=x_j$, summing over $\ell\le v/B^2$ costs $O(v/B^{5/3})$. Summing this over $j\le N/B^4$ gives $O(N/B^{11/3})=O(N^{3/14})$. The starting prefix $A(Z)$ fits the same bounds, since its child arguments are $\le\sqrt Z<B$. The smaller recursive prime counts also share the table. After three root steps an argument is at most $N^{1/8}\le B$, and each node has at most $O(\log N)$ children.

The resulting deterministic bounds are $\widetilde O(N^{3/7})$ time and $\widetilde O(N^{3/14})$ space, using exact arithmetic on $O(\log N)$-bit integers. The supplied version uses unsigned 128-bit arithmetic and accepts $0\le N<2^{90}$. It repairs every floating-point root estimate by integer comparison. At $N=2^{64}$ it returns one, and at $N=10^{20}$ it returns zero, in agreement with published counts. The proposed modulo-256 test at $10^{40}$ still requires the higher moments. [OEIS A153450](https://oeis.org/A153450) · [OEIS A006880, published counts](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A006/A006880.seq) · [Pawlewicz on exact squarefree counts](https://arxiv.org/abs/1107.4890) · [The ten-billion input](prime-count-bits.md)

## Reproduction

The command also accepts `N i k` with $0\le i<k$. The XOR of all $k$ outputs is the parity for $N$. The direct-divisor sum uses disjoint integer intervals with boundaries $\lfloor Y(i/k)^3\rfloor$. The grouped sum uses boundaries $\lfloor Ki/k\rfloor$ with $K=\lfloor N/(Y+1)^2\rfloor$. Each part starts its descending squarefree prefix at the lesser of the previous threshold $Z$ and the largest argument it needs. Part zero includes the correction from higher prime powers exactly once. The result follows from the same two finite sums and permits independent runs with different partitions. [Implementation](quartic_parity.cpp) · [Component checks](check_parity_components.cpp)

From the evidence directory, compile with GCC or Clang on a platform supporting unsigned 128-bit integers. The band verifier uses python-flint 0.9.0. The sample checker compares the integer enclosures, parities, full reference counts and exact squares. The component checker compares 12,000 rational floor blocks with direct division, including blocks next to an integral ordinate. It also checks the three prefix functions against elementary sieves at every input below 2,200, every multiple of 1,271 through 1,500,000 and the final endpoint.

~~~sh
c++ -std=c++20 -O3 check_parity_components.cpp -o /tmp/check-parity-components
/tmp/check-parity-components
c++ -std=c++20 -O3 quartic_parity.cpp -o /tmp/quartic-parity
/tmp/quartic-parity 100000000000000000000
python3 check_parity_samples.py --parity /tmp/quartic-parity
python3 diagonal_bits.py --through 21001
~~~

For the Lean proof, set `evidence_dir` to this directory and run from the project's pinned formal-conjectures checkout.

~~~sh
parity_build=$(mktemp -d)
cp "$evidence_dir/PrimePowerBits.lean" "$parity_build/"
lake env lean -DwarningAsError=true -R "$parity_build" -o "$parity_build/PrimePowerBits.olean" "$parity_build/PrimePowerBits.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true "$2/CoprimePairs.lean"' _ "$parity_build" "$evidence_dir"
~~~

At $x=2{,}503{,}191$ the XOR of 32 disjoint parts gives odd parity. It removes the five even square roots in the published interval. Both prime-counting methods also agree on every smaller correction in the parity formula. [Component bits and corrections](composite-output-certificate.json) · [Remaining roots](reduced-slopes.md#two-larger-inputs)
