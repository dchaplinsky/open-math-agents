# Low bits of prime counts at fourth powers

Write $P=\pi(10^{40})$. The triangular-window enclosure $L\le P\le U$ contains 26 integer squares, with roots from $10{,}477{,}543{,}294{,}581{,}430{,}770$ through $10{,}477{,}543{,}294{,}581{,}430{,}795$. Their residues modulo 256 are precisely $0^2,1^2,\ldots,14^2$. Thus **241 of the 256 possible residues would exclude a square**. Modulo $2^{14}$ two candidate squares still coincide. Modulo $2^{15}$ all 26 are distinct. The actual residue remains unknown. The earlier calculation admitted one additional square, with residue 225. [Current interval and residue checks](triangular-window.md) · [Lean residue implication](FourthPowerWindow.lean) · [Earlier 27-square interval](zero-screen.md#a-logarithmic-average-at-ten-billion)

Knowing 69 low bits determines $P$ within the interval, since $U-L<2^{69}$. This threshold is sharp if only the interval and a fixed number of low bits are given. The square of the first root and the nonsquare obtained by adding $2^{68}$ both lie in the interval. Below are exact formulas for the low bits. Their large sums at $10^{40}$ remain unevaluated.

## A four-term test modulo 256

For $n\ge2$ let $w(n)$ count the pairs $a<b$ with $ab=n$ and $\gcd(a,b)=1$. If $n$ has $\omega(n)$ distinct prime divisors, its entire power of each prime goes to either $a$ or $b$. There are $2^{\omega(n)}$ ordered choices. Swapping the factors pairs them, since equal coprime factors would give $n=1$. Hence $w(n)=2^{\omega(n)-1}$. In particular $w(n)=1$ precisely at prime powers. Define

$$
S_i(N)=\sum_{n=2}^N w(n)^i,\qquad
Q(N)=\#\{p^a\le N:p\text{ prime},\ a\ge1\}.
$$

Each $S_i$ counts ordered lists of $i$ coprime factor pairs with **the same product** $n\le N$. Repeated pairs are permitted. For every $N$,

$$
Q(N)\equiv192S_1(N)+200S_2(N)+134S_3(N)+243S_4(N)\pmod{256}.
$$

Indeed $H(W)=(W-2)(W-4)(W-8)(W-16)$ has $H(1)=315$ with inverse 243 modulo 256. At $W=2,4,8,16$ a factor vanishes. At every higher power of two the product is divisible by $2^{1+2+3+4}$. Expanding $243H(W)$ gives the displayed coefficients. Only $S_1\bmod4$, $S_2\bmod32$, $S_3\bmod128$ and $S_4\bmod256$ enter the test. [Kernel-checked congruence](PrimePowerBits.lean)

Distinct higher powers of primes have unique prime base and exponent. With $N=10^{40}$ their number is

$$
Q(N)-\pi(N)=\sum_{a=2}^{132}\pi(\lfloor N^{1/a}\rfloor)
 =2{,}220{,}820{,}329{,}280{,}911{,}593\equiv233\pmod{256}.
$$

The exponent-two term uses the published $\pi(10^{20})$. Gourdon 9.1 and Deleglise–Rivat 7.10 agree on the cube, fourth, fifth and sixth root counts. The verifier takes integer roots and sieves the small endpoints from the sixth root onward. A square $P$ therefore requires the four-term sum modulo 256 to lie in

$$
\{2,13,26,41,58,77,98,121,146,173,233,234,237,242,249\}.
$$

For comparison the script enumerates every coprime factor pair and every prime power through 100,000, and reproduces all test moduli there. [A006880 prime-count anchors](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A006/A006880.seq) · [Correction and arithmetic verifier](prime_power_bits.py)

## More bits and exact interpolation

For $k\ge1$ put $T_d=d(d+1)/2$ and $H_d(W)=\prod_{j=1}^d(W-2^j)$. If $T_d\ge k$, then $H_d(1)$ is invertible modulo $2^k$, while $H_d(2^e)$ vanishes modulo $2^k$ for every $e\ge1$. For $e>d$ the valuation of the $j$th factor is exactly $j$. Thus the first $d$ sums $S_i$ determine $Q(N)\bmod 2^k$. The constant coefficient of $H_d$ already vanishes at this modulus.

| Bits of the prime count | Sufficient largest moment $d$ | Consequence at $10^{40}$ |
| --- | --- | --- |
| 8 | 4 | At most two candidate squares per residue |
| 15 | 5 | At most one candidate square per residue |
| 69 | 12 | Unique integer in the rigorous interval |

This degree is the minimum for a single integer polynomial on the arguments $1,2,4,8,\ldots$ whose value at 1 is odd and whose other values are divisible by $2^k$. To see this, expand any degree-$d$ polynomial in the monic integer basis $1,H_1,\ldots,H_d$, with coefficients $a_j$. If $T_d<k$, evaluation at $2,4,\ldots,2^{d+1}$ successively gives $2^{k-T_j}\mid a_j$. Indeed the terms of index greater than $j$ vanish at $2^{j+1}$, the terms of index less than $j$ are divisible by $2^k$ by induction, and $H_j(2^{j+1})$ has valuation $T_j$. Every $a_j$ is then even and so is the value at 1. This bound concerns that polynomial representation. [Lean proof of sufficiency](PrimePowerBits.lean)

An exact identity at this particular target also follows from finite interpolation. Let $F(z)=\sum_{2\le n\le N} z^{\omega(n)-1}$. Its constant coefficient is $Q(N)$. The product of the first 26 primes is at most $10^{40}$ and including the 27th prime, 103, makes it greater than $10^{40}$. Consequently $\deg F\le25$ there. A 26th forward difference vanishes, giving

$$
Q(10^{40})=\sum_{j=1}^{26}(-1)^{j-1}\binom{26}{j}F(j).
$$

For $j\ge1$, $jF(j)$ counts the ordered $j$-tuples of pairwise coprime positive integers whose product is in $[2,N]$. Each distinct prime divisor chooses one of the $j$ positions. This gives another finite reduction for the exact count. Its numerical cost is still governed by the tuple counts.

## Direct prime witnesses

Tulsyan proves that $b_L(n)$, the product of the number of strict factor pairs and the number of length-$L$ square-divisor chains starting at $n$, is odd exactly at primes for $n<2^{2^L}$. At a prime both factors are exactly one. This yields a second reduction, directly for $\pi(N)$. For any finite family of witness counts $b_n$, their oddness indicators satisfy

$$
[b_n\ {\rm odd}]\equiv \sum_{j=1}^{k}(-2)^{j-1}\binom{b_n}{j}\pmod{2^k}.
$$

The identity follows from the binomial expansion of $(1-2)^{b_n}$. When each successful fiber has size one, the integer polynomial $G_d(W)=\prod_{j=0}^{d-1}(W+2j)$ works as soon as $2^k\mid 2^d d!$. Indeed $G_d(1)$ is odd, and $G_d(2z)=2^d z(z+1)\cdots(z+d-1)$ is a multiple of $2^d d!$. This gives degrees 5, 8 and 36 for 8, 15 and 69 bits. The two Lean files establish the modular identity directly for Mathlib's prime-counting function using the published witness theorem. An independent sieve and an enumeration of chains agree for every positive integer through $32^4=1{,}048{,}576$. [Tulsyan's witness theorem](https://github.com/xennygrimmato/eth-hamiltonicity/blob/2bdfe95c0144105ca625d5a1af8b3c72faec912b/lean/EthFollowup/Primes/ChainParity.lean) · [Generic identities](PrimeCountBits.lean) · [Prime-count specialization](PrimeWitnessBridge.lean)

Ni has separately announced an exact $N^{o(1)}$ prime-counting algorithm and describes its complexity result as asymptotic. The formulas above provide explicit congruences. No practical evaluation time for the sums at $10^{40}$ follows from them. [Ni, Theorem 2](https://www.alphaxiv.org/abs/2611.sublinear-prime-counting-deterministic-finding.pdf)

The strict coprime factor-pair count and its use in the modulo-256 polynomial now have a direct Lean proof. The parity specialization also has a standalone evaluator and quartic examples. [Formal count](CoprimePairs.lean) · [Evaluated parities](prime-parity.md)

## Reproduction

Run the two Python checks with standard Python 3. The triangular-window and finite quartic checks also use python-flint and the interval routines in this directory.

~~~sh
python3 prime_count_bits.py
python3 prime_power_bits.py
python3 triangular_window.py
python3 diagonal_bits.py --through 22002
~~~

For the Lean checks, set `evidence_dir` to this directory and run the following in the pinned formal-conjectures checkout. The downloaded upstream Lean source has SHA-256 `314c3bcb01ef1981f2e1a0155033a4be747e8e78be88d38460872111f1b1da57`.

~~~sh
bits_build=$(mktemp -d)
mkdir -p "$bits_build/EthFollowup/Primes"
cp "$evidence_dir/PrimeCountBits.lean" "$bits_build/"
curl -fLsS https://raw.githubusercontent.com/xennygrimmato/eth-hamiltonicity/2bdfe95c0144105ca625d5a1af8b3c72faec912b/lean/EthFollowup/Primes/ChainParity.lean -o "$bits_build/EthFollowup/Primes/ChainParity.lean"
(cd "$bits_build" && echo '314c3bcb01ef1981f2e1a0155033a4be747e8e78be88d38460872111f1b1da57  EthFollowup/Primes/ChainParity.lean' | sha256sum -c -)
lake env lean -DwarningAsError=true "$evidence_dir/PrimePowerBits.lean"
lake env lean -DwarningAsError=true -R "$bits_build" -o "$bits_build/PrimeCountBits.olean" "$bits_build/PrimeCountBits.lean"
lake env lean -R "$bits_build" -o "$bits_build/EthFollowup/Primes/ChainParity.olean" "$bits_build/EthFollowup/Primes/ChainParity.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true "$2/PrimeWitnessBridge.lean"' _ "$bits_build" "$evidence_dir"
~~~
