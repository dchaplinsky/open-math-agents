# A square test from primitive triples of factors

Let $F(N)$ be the number of ordered triples of positive integers $(a,b,c)$ such that $abc\le N$ and $\gcd(a,b,c)=1$. If

$$F(10^{40})\equiv4\pmod9,$$

then the number of primes up to $10^{40}$ is congruent to two modulo three, which excludes all 26 candidate squares at this input. The actual residue of $F(10^{40})$ remains unknown. The implication follows from a congruence valid at every integer $N\ge1$. Lean checks the congruence for Mathlib's ordinary prime count and the implication for squares. [Formal proof](PrimitiveTriples.lean) · [The 26 candidates](psi-targets.md)

## The congruence

Write $r_e=\lfloor N^{1/e}\rfloor$ and $C_3(N)=\sum_{e=2}^{\lfloor\log_2N\rfloor}e\,\pi(r_e)$. Then

$$
\frac{F(N)-1}{3}\equiv\pi(N)+C_3(N)\pmod3 .
$$

At a fixed prime power $p^e$ dividing $abc$ exactly, the three exponents must sum to $e$, and at least one exponent must be zero. There are exactly $3e$ choices for $e>0$. Around the cyclically ordered triple there is a unique zero immediately followed by a positive exponent. Choose that position in three ways. The exponent after the positive one can be any integer from zero through $e-1$. Choices at distinct primes are independent by unique factorization. Hence the number of primitive triples of product $n>1$ is $\prod_{p^e\parallel n}3e$. Cyclic permutation makes orbits of size three because the only constant primitive triple is $(1,1,1)$. After division by three, a prime power contributes its exponent, and any product with two distinct prime divisors contributes a multiple of three. Summing and grouping higher prime powers by exponent gives the formula. [Triple bijection, higher-power regrouping and square test in Lean](PrimitiveTriples.lean)

At $N=10^{40}$ the correction is $4{,}441{,}641{,}385{,}749{,}644{,}216\equiv2\pmod3$. A square count requires $F(N)\equiv1$ or $7\pmod9$. At $N=2{,}503{,}191^4$, the particular root $907{,}397^2$ requires $F(N)\equiv4\pmod9$. These corrections use exact prime counts only through $\sqrt N$. Two integer-power inequalities check each rounded root. [Correction verifier](primitive_orbits.py) · [Reference counts](prime_power_bits.py)

## An integer computation

Put $y=\lfloor N^{1/3}\rfloor$, let $D_j(u)$ count ordered positive $j$-tuples of product at most $u$, and set $H(u)=(D_3(u)-\lfloor u^{1/3}\rfloor)/3$. Möbius inversion on the common divisor gives

$$
\frac{F(N)-1}{3}=\sum_{d\le y}\mu(d)H\bigl(\lfloor N/d^3\rfloor\bigr).
$$

Indeed the diagonal tuples have entries $a=b=c$, and exactly one of them is primitive. For $v\ge1$ and $z=\lfloor v^{1/3}\rfloor$, every triple of product at most $v$ has at least one entry at most $z$. Inclusion and exclusion over the three entries gives

$$
H(v)=\frac{z^3-z}{3}+
\sum_{a\le z}\left(D_2(\lfloor v/a\rfloor)-\sum_{b\le z}\left\lfloor\frac{v}{ab}\right\rfloor\right).
$$

For $u=\lfloor v/a\rfloor$, split the pair count at $r=\lfloor\sqrt u\rfloor$. Then $D_2(u)=2\sum_{b\le r}\lfloor u/b\rfloor-r^2$ and $r\ge z$. The work for $H(v)$ is $O(v^{2/3})$ since $\sum_{a\le z}\sqrt{v/a}\le2\sqrt{vz}$. The Möbius sum costs $O(N^{2/3})$ arithmetic operations because $\sum d^{-2}$ converges. A sieve through $\max(10^4,\lfloor N^{1/3}\rfloor)$ supplies Möbius values and small prime counts. The larger prime counts in the correction are computed recursively by the same congruence. Their arguments are at most $\sqrt N$, and after the next root they fit the sieve. The implementation uses $O(N^{1/3}+10^4)$ space and processes $0\le N<2^{63}$. Its runtime limits direct evaluation at large inputs. [C++ implementation](quartic_thirds.cpp)

At $x=2{,}536$ a rigorous analytic interval admits $1{,}168{,}016^2$. The primitive-triple calculation gives $\pi(x^4)\equiv2\pmod3$, which excludes every square at this input. The independently obtained full count is $1{,}364{,}261{,}560{,}349$. Direct enumeration of triples by their common divisor also verifies all local weights through $12{,}000$. [Modular examples and boundary checks](primitive_orbits.py) · [Exact count ledger](diagonal-exact.csv)

## Other odd primes

For any odd prime $\ell$, let $F_\ell(N)$ count ordered primitive $\ell$-tuples of product at most $N$. The same argument gives the following identity in the field of residues modulo $\ell$.

$$
\frac{F_\ell(N)-1}{\ell}
\equiv \pi(N)+
\sum_{\substack{2\le e\le\lfloor\log_2N\rfloor\\ \ell\nmid e}} e^{-1}\pi(r_e)
\pmod\ell .
$$

For exponents at one prime, the generating function of all primitive assignments is $(1-z^\ell)/(1-z)^\ell$. Its positive-degree coefficients are multiples of $\ell$. After removing the constant and dividing by $\ell$, reduce modulo $\ell$. The numerator becomes $\sum_{j=1}^{\ell-1}z^j/j$ because $\binom{\ell-1}{j-1}\equiv(-1)^{j-1}\pmod\ell$. The denominator becomes $1-z^\ell$. The coefficient at degree $e$ is therefore zero for $\ell\mid e$ and $e^{-1}$ otherwise. Contributions at integers with at least two distinct prime divisors vanish after the division. This proves the identity. At $\ell=3$ each nonzero residue equals its inverse. The all-odd-prime argument is a written proof. Actual gcd counts and binomial products have independent numerical checks. [Verifier](primitive_orbits.py)

For the 26 possible roots at ten billion, modulus 58 is the smallest positive modulus that distinguishes their squares, and 79 is the smallest prime that does so. The residues modulo $2,6,30,210,2310$ distinguish respectively $2,4,12,24,26$ squares. Any computed residue outside the corresponding set settles this input. A residue inside a singleton class identifies the square that would need an equality check. [Exact enumeration](primitive_orbits.py)

The odd primes through 59 also give a finite reconstruction of the actual count. Their product is $961{,}380{,}175{,}077{,}106{,}319{,}535$, larger than the width of the proved prime-count interval. For each of these sixteen primes $\ell$, one value $F_\ell(10^{40})\bmod\ell^2$ determines the ordinary count modulo $\ell$ by the formula above. The Chinese remainder theorem then specifies the unique integer in the interval. This reduction leaves the sixteen tuple counts to evaluate. [Prime-count interval](triangular-window.md) · [Verification of the product](primitive_orbits.py)

~~~sh
c++ -O3 -std=c++20 quartic_thirds.cpp -o /tmp/quartic-thirds
python3 primitive_orbits.py --thirds /tmp/quartic-thirds
~~~
