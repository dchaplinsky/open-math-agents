# Perfect-power products of prime counts

Sun asks whether $\pi(x^n)\pi(y^n)=z^n$ can hold for positive integers $x,y,z$ and any $n\ge3$.
Here $\pi(t)$ counts primes at most $t$. The following results support the project's
[quartic reduction](https://github.com/lefttosolve2/open-math-agents/pull/153704)
and [odd-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/156922).
The unrestricted conjecture remains open. [Sun's conjecture on OEIS](https://oeis.org/A262700)

| Range | Result |
| --- | --- |
| Bounded root, every exponent $d\ge3$ | Every positive root through 5,000 is excluded for arbitrary inputs. A Lean theorem gives a finite search for each specified root. [Proof and computation](bounded-roots.md) |
| Both inputs at most 100 | All 4,950 unordered pairs with $2\le x\le y\le100$ are excluded for **every** exponent $n\ge3$. An input of one gives zero. [Proof and computation](exponent-cutoff.md) |
| Fixed inputs $x,y\ge2$, arbitrary exponent | Writing $a=xy$, every exponent $n\ge16a\log(2a)$ is excluded. [Lean proof](ExponentCutoff.lean) |
| Fixed exponent $n\ge3$, both inputs varying | The proportion of pairs giving an $n$th power tends to zero, including in rectangles with arbitrary positive first-side lengths. [Lean proof and quantitative bounds](pair-count.md) |
| Prime output roots with arbitrary inputs, and all integer roots with equal inputs | For any fixed $0\le a<1/2$, even allowing all exponents $3\le d\le P^a$, each class has $o(\pi(P))$ distinct roots up to $P$. There are also growing blocks of consecutive excluded diagonal roots. [Proof](pair-count.md#counting-output-roots) |
| Quartic roots of the form $cp$ | For almost every prime $p$, all 36 coefficients $c$ dividing 100,000 are simultaneously excluded for arbitrary inputs. [Cofactor theorem and certificate](pair-count.md#composite-roots-with-a-fixed-coefficient) |
| Quartic square-indexed prime gaps | If two sufficiently large roots $m<n$ both give diagonal hits, then $n-m>m^g$ for every fixed $0\le g<1/2$, with the threshold depending on $g$. [Short-interval theorem and Lean deduction](pair-count.md#separation-of-square-indexed-prime-gaps) |
| Quartic product, $1\le z\le 435{,}563$ | Every root is excluded, for every pair of inputs. |
| Quartic product, $1\le z\le1{,}000{,}000$ | Nine candidate triples remain. The least has $z=435{,}564$, $x=2$, and $y=751{,}250$. [Remaining triples](remaining-products.csv) |
| Quartic root $z$ a prime power | All 5,762,859 prime powers through 100,000,000 are excluded. Through one trillion both counts would have to equal $z^2$. [Proof and verification](prime-power-roots.md) |
| Quartic square counts | Every input through 17,783 and every root through 51,221,826 is excluded. [Exact counts and verification](#square-counts-through-input-17783) |
| Quartic counts modulo a prime power | For every prime $p$, some $y$ among $2,3,6,11,29$ has $\pi(y^4)$ square modulo $p^e$ for every positive $e$. [Lean proof including the prime counts](LocalPrimePowers.lean) |
| Frequency of equal-input square counts | The number of hits up to $X$ is $O(X^{6/7}(\log X)^{-3/14})$. The written proof uses Alpöge's formally verified Riemann hypothesis. [Proof and near-miss estimates](pair-count.md#a-power-saving-for-equal-inputs) |

The exponent and input cutoffs and the density consequence of the published prime-gap theorem are Lean-checked.
The finite exclusions use reproducible software computations. The bounded-input runs at 128 and
192 bits reproduced identical candidate ledgers. [All-exponent check](bounded-inputs.json)
· [Bounded-root check](bounded-roots.md) · [Quartic zero certificate](zero-certificate.json)

## Quartic search

Order the inputs so that u = π(x⁴) ≤ v = π(y⁴). If uv = z⁴ and z ≤ Z, then u ≤ Z².
For Z = 1,000,000 the exact count π(2341⁴) = 1,001,200,523,719 exceeds Z².
Thus x is smaller than 2341 regardless of y. For each prime power pᵉ exactly
dividing u, the root z must be divisible by p raised to the ceiling of e/4.
Multiplying these divisors gives b. Each multiple z of b between √u and Z forces
one possible value v = z⁴/u. This enumerates 445,063 distinct v.

With primes numbered from p₁ = 2, v occurs as π(y⁴) exactly when the interval
[pᵥ, pᵥ₊₁) contains a fourth power. The finite search equivalence and the monotone
stopping criterion are checked in [QuarticSearch.lean](QuarticSearch.lean). The submitted reduction proves that for each positive root it suffices to test square indices and complementary divisor pairs using these prime gaps. [Formal reduction](https://github.com/dchaplinsky/open-math-agents/blob/a92a38a81e875702209840ec96d25fe7dcf17cc3/reductions/oeis-a262700.R1.H2.R1.lean)

We used exact prime counts for 2 ≤ y ≤ 2341. At each larger y we enclosed π(y⁴)
using finite-range theorems and Arb interval arithmetic. Below and including 10¹⁹
we used Büthe's one-sided bound. Above 10¹⁹ we used Johnston's two-sided bound within
its proven range through 2.169 × 10²⁵. Both constants apply unconditionally over
these ranges. At y = 1,751,643 the certified lower endpoint is 166,664,247,425,350,625,315,469.
It exceeds the largest target, so monotonicity also rules out every larger y.
Two implementations reproduced the same 48 triples with 128-bit and 192-bit
interval arithmetic. The first searched the sorted target values for each input.
The second searched the table of disjoint input intervals for each target.
[Büthe, Theorem 2, (1.9)–(1.10)](https://arxiv.org/pdf/1511.02032#page=2)
· [Johnston, Proposition 3.1](https://link.springer.com/article/10.1007/s11139-022-00616-x)

For the first of those 48 triples, π(80,433⁴) = 947,846,364,452,115,034.
The required value 48,834⁴/6 = 947,846,356,655,552,856 is smaller by
7,796,562,178. The two exact prime-counting methods agree. [Exact counts](first-product-exact.json)

Two explicit-formula calculations then excluded 16 of the original 48 triples.
The larger calculation used 2,001,052 certified zeros from Andrew Odlyzko's
table. Direct ball summation checked each extra exclusion obtained from that
table. Twelve additional exact prime counts, one checked with both Gourdon and
Deleglise–Rivat in different releases of primecount, brought the remaining list
to 21 triples. A refinement using the integrated explicit formula then ruled out two of those 21, including the former smallest candidate $z=290{,}958$. Additional exact counts for $z=332{,}024$, $354{,}620$, and $404{,}388$ left 16 triples. Of the original 48 triples, interval bounds excluded 19 and exact counts excluded 16 at that stage, with three in both groups. This covered every quartic root through 402,005. [Integral refinement and direct sums](integrated-bound.md) · [Interval proof and reproduction](zero-screen.md)
· [Additional exact counts](additional-exact.csv) · [Current candidate table](remaining-products.csv)

The next computation bracketed 99,076,598 additional zeta zeros up to height 44 million, charged all 2,296,704 unbracketed zeros their full possible contribution, and excluded four more quartic triples. An exact count at $245517^4$ also excluded $z=598{,}325$. At that stage the least remaining root was 416,010. [Proof and reproducible grid computation](grid-bound.md) · [Remaining triples](remaining-products.csv)

Two exact Gourdon counts then ruled out $z=416{,}010$ and $z=591{,}745$. The complete unrestricted-input quartic search through one million now leaves nine triples, beginning at $z=435{,}564$. [Exact counts](additional-exact.csv) · [Remaining triples](remaining-products.csv)

For prime-power roots, both factors must be powers of the same prime. Testing those exponents rules out every prime-power root through 100 million and every pair of unequal counts at a prime-power root through one trillion. [Lean proof, count intervals, and exact checks](prime-power-roots.md)

### Square counts through input 10,000

For the square question, the interval at y = 7679 already lies wholly above 10¹⁴.
The prefix has no square counts. For the other inputs the enclosures left 879
possible squares. We evaluated all 879 using Gourdon and Deleglise–Rivat in
primecount 7.10. The two methods agreed at every input and every value differed
from the proposed square. The finite classifications use software computation.
The Lean files verify the mathematical search criteria. [Exact square checks](diagonal-exact.csv)

Extending the root limit from 10 million to 16 million leaves 349 further candidate inputs. Another 43 take the search through input $y=10{,}000$. Two implementations of Büthe's finite-range inequalities produce the same 392 candidates at 128 and 192 bits. At $y=10{,}000$ the upper bound is $279{,}238{,}344{,}248{,}558$. At $y=10{,}001$ the lower bound is $279{,}346{,}927{,}946{,}297$. The square of $16{,}713{,}674$ lies strictly between these bounds, so monotonicity covers every larger input for roots through that limit. The two exact methods agree on all 392 candidates. One close count is $\pi(8019^4)=10{,}880{,}647^2+1028$. [Exact counts from Gourdon 9.1 and Deleglise–Rivat 7.10](diagonal-band.csv) · [Verifier for both bands](diagonal_band.py) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

We also ranked candidates among inputs from 9,780 to 35,000 using truncated zeta-zero sums. Exact Gourdon 9.1 counts exclude eight individual targets beyond 10,000. The ranking only selected which counts to compute. [Eight exact counts](diagonal-targeted.csv)

### Square counts through input 17,783

Every input from 10,001 through 17,782 has an exact count in the new ledger. The closest of these is $\pi(10{,}144^4)=17{,}181{,}426^2+5182$. Two direct prime-counting algorithms also give $\pi(17{,}783^4)=2{,}623{,}675{,}477{,}387{,}759$, strictly between $51{,}221{,}826^2$ and $51{,}221{,}827^2$. Together with the preceding range this excludes every $2\le x\le17{,}783$. By monotonicity it also excludes every $1\le m\le51{,}221{,}826$ in $\pi(x^4)=m^2$ for arbitrary $x\ge2$. [Full ledger](diagonal-grid.csv) · [Ten independent direct counts](diagonal-direct.csv)

For $A=10^9\lfloor x^4/10^9\rfloor$ and $B=A+10^9$, use Andrey Kulsha's published $\pi(A)$ and $\pi(B)$. Decode the signed two-byte increments in pi.dat to get $b_k=\operatorname{round}(3(\pi(10^9 k)-\operatorname{li}(10^9k))/2)$. The nearest integer to $\operatorname{li}(10^9k)+2b_k/3$ recovers $\pi(10^9 k)$ since the rounding error is at most $1/3$. Arb certifies the rounding at every endpoint used. The SHA-256 of the data archive is in the verifier. All 19,000 distinct common checkpoints in Tomás Oliveira e Silva's $10^{12}$ and $10^{13}$ tables agreed, up to $10^{17}$. [Kulsha's billion-step archive and encoding](http://www.primefan.ru/stuff/primes/table.html) · [Oliveira e Silva's tables](https://sweet.ua.pt/tos/primes.html)

Sieve the shorter of $(A,x^4]$ and $(x^4,B]$ and add or subtract its count from the corresponding endpoint. At all 1,268 inputs where the finite-range inequalities allow a square, sieve both sides. The lower segments used primesieve 12.18 and the upper segments used 12.0. Their two answers agreed at every one of those inputs. Direct Gourdon 9.1 and Deleglise–Rivat 7.10 computations independently confirm ten selected prime counts including the closest miss, both ends of the table extension, and the stopping value. The exact ledger depends on the published endpoint counts. The verifier can re-read the archive, match the second table, and re-sieve the segments. [Verifier](diagonal_grid.py) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

The first root beyond the old cutoff, $m=16{,}713{,}675$, can also be excluded by working backwards. The prime at index $m^2$ is $10{,}004{,}000{,}665{,}396{,}021$. Its successor is exactly 30 larger. Both lie strictly between $10{,}001^4$ and $10{,}002^4$. Starting from the direct count at $10{,}001^4$, sieving up to but excluding the first prime counts an additional $1{,}774{,}837$ primes. Sieving the two singletons and the open gap verifies both indices. [Prime-gap equivalence](QuarticSearch.lean) · [Recomputation with either sieve library](diagonal_grid.py)

~~~sh
python3 diagonal_band.py
python3 diagonal_grid.py --archive /path/to/pi.zip --silva /path/to/oliveira-tables
python3 diagonal_grid.py --below-library /path/to/libprimesieve.so.12.18 --above-library /path/to/libprimesieve.so.12.0.0
~~~

For the much larger individual input $x=10^{10}$, an explicit-formula calculation with 2,001,052 certified positive zeta zeros leaves 29 possible roots. The published count at $x=10^7$ is $2\bmod4$, which excludes that input outright. [Large-input calculation and proof](zero-screen.md#the-input-ten-billion)

### Equal inputs and prime-power moduli

The prime counts at $2^4$, $6^4$ and $11^4$ are $6$, $210$ and $1715$. Their product is $1470^2$. For any prime $p>7$, these counts are units modulo $p$. If all three were quadratic nonresidues, their product would have Legendre symbol $-1$, whereas $1470^2$ has symbol $+1$. A unit square modulo an odd prime lifts to every power of that prime. At $p=3,7$ use $\pi(3^4)=22$, at $p=5$ use $\pi(2^4)=6$, and at $p=2$ use $\pi(29^4)=57097\equiv1\pmod8$. Thus each fixed prime admits a single input that works at all its powers. Lean proves the lifting, verifies all five prime counts with a proved sieve, and checks the quantifiers. [Kernel-checked theorem](LocalPrimePowers.lean)

The same product identity applies to any integer-valued completely multiplicative function $f$. The product $f(6)f(210)f(1715)=f(1470)^2$ is nonnegative, so at least one value is nonnegative. In particular the Jacobi symbol at any fixed odd denominator cannot equal $-1$ at all three inputs. The Lean file proves this general sign statement. [Multiplicative character lemma](LocalPrimePowers.lean)

The choice of input matters for composite moduli. For example, none of these five counts is a square modulo 40, while $\pi(8^4)=564\equiv2^2\pmod{40}$. A stronger finite example is $\pi(1325^4)=111{,}200{,}781{,}241$. It is $1$ modulo $8$ and has a nonzero square residue at every odd prime through $43$ except $11$. At $11$ it is $11^2$ times a unit congruent to $9$. Lifting and the Chinese remainder theorem make this same count a square modulo **every** integer whose prime factors are at most $43$. It is a quadratic nonresidue modulo $47$. [Exact input table](prefix.csv)

## Reproduce the results

Use Python with python-flint 0.9.0, GNU coreutils (for `factor`), and a primecount
executable with 128-bit input support. The square-count ledger and the first quartic exact check used version 7.10.
The additional exact ledger records the version and algorithm for each count.
Run the commands in this directory. [primecount](https://github.com/kimwalisch/primecount)
· [Arb real interval functions](https://python-flint.readthedocs.io/en/latest/arb.html)

```sh
python3 screen.py --prefix prefix.csv --output reproduced-screen.json
python3 resolve.py reproduced-screen.json reproduced-diagonal.csv --kind square --max-y 7678 --workers 2
python3 audit.py --prefix prefix.csv --screen reproduced-screen.json --ledger reproduced-diagonal.csv --first first-product-exact.json
primecount 41854009591227965121 --gourdon --threads=4
primecount 41854009591227965121 --deleglise-rivat --threads=4
python3 check_candidates.py
python3 diagonal_band.py
```

To recompute the 392 counts in the extension, pass the Gourdon 9.1 and Deleglise–Rivat 7.10 primecount executables to `diagonal_band.py --gourdon PATH --deleglise-rivat PATH`. The verifier checks the original 879 exact candidates and both interval implementations on every run.

To reconstruct the supplied prefix from both prime-counting methods, use
`python3 make_prefix.py reproduced-prefix.csv`. Its SHA-256 digest is
`1c9dc8260292208236a4ffda1a3ca74184b9baa3e7d4a33adfa7035e60d3a108`.
[Original screen and candidate values](screen.json)

The Lean checks use Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From the project's pinned
formal-conjectures checkout, run `lake env lean -DwarningAsError=true` with the
absolute path to each Lean file. Each axiom audit lists only `propext`,
`Classical.choice`, and `Quot.sound`.
