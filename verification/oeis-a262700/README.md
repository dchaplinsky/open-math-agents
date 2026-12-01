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
| Composite prime-power roots of the full quartic product | Of 80,070 such roots through one trillion, only $907{,}397^2$ at input $2{,}503{,}191$ remains. Every composite prime-power root through 823,369,315,608 is excluded at arbitrary inputs, as is every $p^e\le10^{12}$ with $e\ge3$. [Proof and surviving pair](power-output-roots.md#all-composite-prime-power-roots-through-one-trillion) |
| Higher even powers and prime-square roots | Through input ten billion the prime count cannot be a sixth power or any higher even power. Among 152,043,591 composite prime powers through $10^{19}$, just seven are possible square roots of a quartic prime count at any input. [Proof, exact counts and seven pairs](fourth-lattice.md) |
| Neighboring fourth-power inputs | The real square roots of the prime counts have strictly increasing successive differences through input 56,234. Every three consecutive inputs in that range include a nonsquare. Every sufficiently large starting input has a run of consecutive nonsquares within a power of its logarithm. [Finite and asymptotic proofs](short-windows.md) |
| Square roots near a straight line | For any real slope, at most one input can have a square root within 1,800 of the line. A certified inverse locates it. For each fixed $0\le a<1$, almost every integer slope $k$ excludes every input even when offsets up to $k^a$ are allowed. [The inverse, density theorem and exact cases](affine-lines.md) |
| Reduced fractions at square hits | If $\pi(x^4)=m^2$, the numerator of $m/x$ in lowest terms is at least 25,168. Outside a universal exceptional set of polylogarithmic size the normalized roots have strictly decreasing secant slopes. [Finite exclusion](reduced-slopes.md) · [Analytic theorem](slope-concavity.md) |
| Powerful square roots | At any input, every positive root through 1,598,560,323 in which all prime factors occur at least twice is excluded. Through one trillion, 76 possible pairs remain. [Proof and exhaustive enumeration](powerful-roots.md) |
| Quartic square counts | Every input through 29,414 and every positive root through 136,583,750 is excluded. From input 22,030 through 56,234 the analytic tests and exact counts leave 3,288 possible inputs. [Proof, exact counts and boundary](power-windows.md) · [Targeted search through two million](wide-search.md) |
| Hits on any fixed integer algebraic curve | An explicit finite decision procedure holds for every nonzero polynomial in the input and root. Every hit has $m^2-x^3\ge6{,}032{,}804{,}317{,}381{,}364$. [Proof, Lean decision procedure and translated cubes](algebraic-curves.md) |
| Inputs and roots with a common base | If $x=a^r$, $m=a^s$ and $\pi(x^4)=m^2$, then $r>18{,}000{,}000{,}000$ and $a^{2r-s}>10^6$. Also $\pi(x^4)$ never equals an integer power of $x$ for any $x\ge2$. [Proof and independent computations](algebraic-curves.md#inputs-and-square-roots-that-share-a-base) |
| Rational ratios at a quartic square hit | The density $\pi(x^4)/x^4$ strictly decreases and $\pi(x^4)/x^3$ strictly increases for all integers $x\ge2$. Every hit satisfies $3528x<m$ and $6m<x^2$. If $\pi(x^4)=m^2$, the reduced numerator of $x^2/m$ exceeds 512. This excludes 12,789 ratios by strict adjacent comparisons and all remaining ratios in the stated range by the finite prefix. [Proof and certificate](prime-ratio.md) |
| Perfect-power inputs to the quartic equation | All 298 perfect powers through 65,536 miss. For every $X$ the number of possible hits among perfect powers up to $X$ is $O_\varepsilon(X^{10/21+\varepsilon})$. [Polynomial theorem and finite calculation](polynomial-inputs.md) |
| Perfect-power output roots | At most $O(M^{1/3}(\log M)^{-1/4})$ perfect-power roots through $M$ can occur on the diagonal. Every sufficiently large triple $n^3,(n+1)^3,(n+2)^3$ contains an excluded root. All binary and decimal output powers through exponent 10,000 are excluded at every input. [Inverse prime-count test and proof](power-output-roots.md) |
| Prime counts modulo three | A count of primitive integer triples gives the ordinary prime count modulo three. Lean verifies the formula at every input. An odd-prime version gives independent modular tests. [Proof and numerical examples](primitive-triples.md) |
| Prime-count parity | A coprime factor-pair sum evaluates the actual parity with $\widetilde O(N^{3/7})$ time and $\widetilde O(N^{3/14})$ space. It rules out individual quartic candidates and reproduces published parities through $N=10^{20}$. [Proof, program and samples](prime-parity.md) |
| The individual input ten billion | Every perfect power of exponent at least three and every prime square is excluded. The 26 remaining square candidates have composite roots. [Proof and factorizations](ten-billion-powers.md) Each requires a separate interval for the normalized Chebyshev deviation, of width at most 0.00000110. A deviation strictly between −8.19876261 and 11.10158429 excludes every square. [Necessary intervals](psi-targets.md) · [Outer enclosure](triangular-window.md) · [Modular tests](prime-count-bits.md) |
| Quartic counts modulo a prime power | For every prime $p$, some $y$ among $2,3,6,11,29$ has $\pi(y^4)$ square modulo $p^e$ for every positive $e$. [Lean proof including the prime counts](LocalPrimePowers.lean) |
| Frequency of equal-input square counts | Every square class has $O_\varepsilon(X^{16/19+\varepsilon})$ inputs up to $X$, uniformly in the class. In particular this bounds the square hits and gives $O_\varepsilon(X^{35/19+\varepsilon})$ quartic solution pairs. [Written proof](pair-count.md#square-classes-and-prime-moduli) |
| Two quartic square hits a fixed distance apart | For each fixed gap $h\ge1$, at most $O_h(X^{2/3}\log(2X))$ starting inputs through $X$ can have square counts at both $n$ and $n+h$. The square-root increments are equidistributed modulo one. [Written proof and Lean equivalence](pair-count.md#two-square-hits-a-fixed-distance-apart) |
| Runs near squares | For each fixed length $r\ge2$ and arc of length $0<\ell<1/2$, the fraction of starts where all $r$ square roots land in the arc modulo one tends to $\ell^2/(r-1)$. The proof also gives the transition for growing runs and shrinking arcs. [Joint distribution and proof](pair-count.md#runs-near-squares-and-far-from-squares) |
| Three consecutive quartic square hits | At most $O((\log X)^5)$ starting inputs through $X$ can have hits at $n,n+1,n+2$. [Written proof and local Lean lemma](pair-count.md#nearby-triples-of-square-hits) |
| Simultaneous prime-power tests | Every pair of primes through one million admits a common input through 123. Among all ordered prime tuples of any fixed length, the limiting fraction that can rule out every input is zero. [Exact pair tests](#tests-with-two-prime-moduli) · [Global proof](pair-count.md#square-classes-and-prime-moduli) |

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

For the individual input $x=10^{10}$, a triangular average and signed zero sums through height 44 million leave 26 possible roots. The published count at $x=10^7$ is $2\bmod4$, which excludes that input outright. [Ten-billion calculation](triangular-window.md) · [Published counts at powers of ten](zero-screen.md#a-logarithmic-average-at-ten-billion)

### Square counts through input 29,414

Across 34,205 inputs, two implementations of weighted prime-power and Chebyshev bounds give the same 4,485 possible squares. The difference of the two explicit formulas removes 46 more. With overlaps accounted for, exact counts and the new interval test together exclude 1,197 of the original 4,485. At the remaining prime-square candidate $x=2{,}503{,}191$, the normalized Chebyshev deviation would have to lie between −16.64998890 and −16.64998719. [Finite ledger](power-windows.md) · [Precise deviation test](psi-targets.md)

### Square counts through input 22,029

The only new inputs at which two finite-range bounds allow a square are $22{,}003$, $22{,}007$ and $22{,}010$. Direct counts exclude all three. At $22{,}030$ the lower bound is strictly greater than $77{,}739{,}924^2$. The new verifier also rechecks the full earlier prefix and every perfect-power input through $65{,}536$. Around $x=10^{10}$, neighboring fourth powers and the central prime-count interval exclude 4,145,002,920 root values globally and leave the same 26 possible at that input. [Finite proof and ledger](polynomial-inputs.md#finite-exclusions) · [Ten-billion root interval](polynomial-inputs.md#the-roots-near-the-input-ten-billion)

### Square counts through input 22,002

For $21{,}002\le x\le22{,}001$, two implementations of Büthe's bounds leave 152 inputs with a possible square. Each has exactly one such square. Gourdon 9.1 excludes all 152. Deleglise–Rivat 7.10 independently reproduces 12 counts, including the eight closest misses. The closest is $\pi(21{,}223^4)=72{,}287{,}402^2+74{,}498$. In particular the previously unresolved input 21,002 has prime count 5,016,603,025,218,378. The ledger contains 154 direct counts including boundary checks. Both analytic programs agree at all 1,002 inputs from 21,002 through 22,003 at 128, 192 and 256 bits. [Exact counts and checks](diagonal-window-extension.csv) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

The interval at $x=22{,}002$ contains no square. At $x=22{,}003$ its lower endpoint is 6,014,680,287,723,579, strictly greater than $77{,}554{,}369^2$, and the only possible square there is $77{,}554{,}370^2$. By monotonicity of the prime count, the preceding finite exclusions therefore rule out every positive root through 77,554,369 at every integer input $x\ge2$. Run `python3 diagonal_bits.py --through 22002` to verify the new band. [Band verifier](diagonal_bits.py)

### Square counts through input 21,001

For $19{,}003\le x\le21{,}000$, two 192-bit interval computations using Büthe's theorem leave 305 inputs with exactly one possible square each. Direct Gourdon 9.1 counts exclude all 305. Deleglise–Rivat 7.10 independently reproduces 14 counts, including the eight nearest misses, the two parity examples below and the boundary checks. The nearest miss is $\pi(19{,}710^4)=62{,}587{,}060^2-29{,}394$. Of the 305 candidates, 141 have the wrong parity. The lowest eight bits suffice to distinguish every prime count from its candidate. [Counts and candidates](diagonal-parity-extension.csv) · [Verification of the two bands](diagonal_bits.py) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

The interval at $x=21{,}001$ contains no square. At $x=21{,}002$ it is $[5{,}016{,}603{,}013{,}586{,}873,\ 5{,}016{,}603{,}036{,}414{,}411]$, which lies above $70{,}827{,}981^2$ and contains only $70{,}827{,}982^2$. Prime counts are nondecreasing. Together with the preceding ranges, this excludes every $2\le x\le21{,}001$ and every positive root $m\le70{,}827{,}981$ at arbitrary $x$. The calculation through 22,002 above resolves this boundary case.

The parity can also be evaluated directly through squarefree common divisors of factor pairs. At $19{,}005$ the only candidate is even and the count is odd. At $19{,}011$ the only candidate is odd and the count is even. The two exact prime-counting algorithms agree on the corresponding full counts. [Parity computation and proof](prime-parity.md) · [Sample comparisons](diagonal-parity-samples.csv)

There is also a separate verified band $55{,}001\le x\le55{,}080$. The enclosures alone exclude 64 inputs. Each of the remaining 16 has one candidate square and a direct nonsquare Gourdon count. The factor-pair program independently supplies the parity at all 16. For instance, at $55{,}047$ the only candidate is $464{,}048{,}333^2$ and the computed prime-count parity is even. The exact count is $215{,}340{,}855{,}407{,}790{,}476$. All enclosures in both new ranges, including the contiguous boundary at 21,002, agreed at 128, 192 and 256 bits. [Parity sample ledger](diagonal-parity-samples.csv) · [Band and reference checks](check_parity_samples.py)

### Square counts through input 19,002

The earlier results below exclude inputs through 18,104. From 18,105 through 19,002, two implementations of Büthe's bounds leave 154 inputs with one candidate square each. Direct Gourdon 9.1 counts exclude all 154. Deleglise–Rivat 7.10 agrees at ten inputs including all six closest candidate misses. The closest of the 154 occurs at $x=18{,}704$, where the count is 186,269 above $56{,}515{,}228^2$. The enclosures and the lowest seven bits of each direct count suffice to reject all 154. [156 direct counts including boundary checks](diagonal-bit-extension.csv) · [Verification of candidates, residues and boundary](diagonal_bits.py)

At 19,003 the interval contains only $58{,}288{,}296^2$ and lies strictly above $58{,}288{,}295^2$. Monotonicity then rules out every positive root through 58,288,295 at every input $x\ge2$. The calculation through 21,001 above resolves this candidate.

### Square counts through input 18,104

Two independent implementations of Büthe's bounds leave 62 candidate squares for $17{,}784\le x\le18{,}101$. Direct Gourdon 9.1 and Deleglise–Rivat 7.10 counts agree on all 62 and at four boundary inputs. In particular $\pi(18{,}101^4)=2{,}811{,}205{,}583{,}995{,}855$. The enclosures at 18,102, 18,103 and 18,104 miss every square. The next interval, at 18,105, contains only $53{,}043{,}625^2$ and lies strictly above $53{,}043{,}624^2$. Monotonicity then excludes every positive root through 53,043,624 for **all** inputs. [66 direct counts](diagonal-class-extension.csv) · [Verification of the enclosures and boundary](quartic_characters.py)

For a separate search between 18,002 and 31,622 we used Andrey Kulsha's trillion-step table, which credits Tomás Oliveira e Silva for the counts. All 9,001 common endpoints in Oliveira e Silva's $10^{14}$-step table agree. At the 2,188 inputs where Büthe's enclosure contains a square, we ranked proximity to the candidate by interpolating the neighboring values of $\pi(t)-\operatorname{li}(t)$. If $A\le t\le B$, the score is the absolute predicted count difference divided by $\sqrt{1+(t-A)(B-t)/((B-A)\log t)}$. The ranking selected 16 direct Gourdon counts, each independently reproduced using Deleglise–Rivat in another release. Eight more candidates were within two billion of an endpoint and were counted with two segmented-sieve libraries. Thirteen fourth powers fell exactly on published endpoints. Every one of these 37 individual counts is a nonsquare. Six of the sixteen direct inputs also occur in the earlier eight-input ledger. Beyond the contiguous cutoff, the sample table certifies the individual inputs listed. [Exact samples](diagonal-trillion-samples.csv) · [Verifier](diagonal_trillions.py) · [Kulsha's table index](http://www.primefan.ru/stuff/primes/table.html) · [Oliveira e Silva's tables](https://sweet.ua.pt/tos/primes.html)

### Equal inputs and prime-power moduli

The prime counts at $2^4$, $6^4$ and $11^4$ are $6$, $210$ and $1715$. Their product is $1470^2$. For any prime $p>7$, these counts are units modulo $p$. If all three were quadratic nonresidues, their product would have Legendre symbol $-1$, whereas $1470^2$ has symbol $+1$. A unit square modulo an odd prime lifts to every power of that prime. At $p=3,7$ use $\pi(3^4)=22$, at $p=5$ use $\pi(2^4)=6$, and at $p=2$ use $\pi(29^4)=57097\equiv1\pmod8$. Thus each fixed prime admits a single input that works at all its powers. Lean proves the lifting, verifies all five prime counts with a proved sieve, and checks the quantifiers. [Kernel-checked theorem](LocalPrimePowers.lean)

The same product identity applies to any integer-valued completely multiplicative function $f$. The product $f(6)f(210)f(1715)=f(1470)^2$ is nonnegative, so at least one value is nonnegative. In particular the Jacobi symbol at any fixed odd denominator cannot equal $-1$ at all three inputs. The Lean file proves this general sign statement. [Multiplicative character lemma](LocalPrimePowers.lean)

The choice of input matters for composite moduli. For example, none of these five counts is a square modulo 40, while $\pi(8^4)=564\equiv2^2\pmod{40}$. A stronger finite example is $\pi(1325^4)=111{,}200{,}781{,}241$. It is $1$ modulo $8$ and has a nonzero square residue at every odd prime through $43$ except $11$. At $11$ it is $11^2$ times a unit congruent to $9$. Lifting and the Chinese remainder theorem make this same count a square modulo **every** integer whose prime factors are at most $43$. It is a quadratic nonresidue modulo $47$. [Exact input table](prefix.csv)

### Tests with two prime moduli

The verifier for the finite results below uses an exact prime count at **every** $2\le x\le17{,}783$. To fill gaps in the earlier ledgers we sieved 6,388 segments from Kulsha's billion-step endpoints. For $2\le x\le10{,}000$, all 9,999 counts agree with the table Charles R. Greathouse IV had already published on OEIS in 2025. [Supplementary counts](diagonal-class-fill.csv) · [Verifier](quartic_characters.py) · [Greathouse's A380331 table](https://oeis.org/A380331/b380331.txt)

Every pair of primes $p,q\le10^6$ has a common input $2\le x\le123$ for which $\pi(x^4)$ is a square modulo **every** positive power of $p$ and of $q$. The inputs through 122 do not suffice for $(2,439{,}961)$. Their first common witness is $\pi(123^4)=12{,}584{,}681$. The verifier divides out powers of each prime and checks the parity of the valuation. For an odd prime it tests the unit by the Jacobi symbol or Euler's criterion. At two the unit must be one modulo eight. Bit-set intersections check all 3,081,007,251 unordered pairs, including repeated primes. Both versions give the same sharp cutoff. The Chinese remainder theorem also covers each modulus made from powers of the pair. [Prime-pair verifier](prime_modulus_pairs.py) · [Exact counts](prefix.csv)

There nevertheless exist two primes, both beyond any prescribed bound, such that **every** $2\le x\le17{,}783$ gives a nonresidue at one or both primes. To see this, assign to each prime factor a pair of signs, encoded in $\mathbf F_2^2$. Each distinct square class of a count imposes the condition that its prime labels sum to a nonzero vector. Remove a prime occurring in at most three remaining classes, together with all of those classes. This empties the system. Reversing the removal order leaves at most three forbidden values whenever a prime receives its label, so one of the four choices works. The verifier factors every count, checks primality and the products, finds this removal order, constructs the labels and rechecks every class. Quadratic reciprocity, the Chinese remainder theorem and Dirichlet's theorem realize each sign coordinate at an actual prime. Lean checks the realization theorem and the implication from a valid finite sign assignment. [Computational certificate](quartic_characters.py) · [Lean realization theorem](PrimeSigns.lean)

The limiting fraction of ordered pairs of primes that reject this entire finite prefix is

$$
\frac{3^{17691}\, 9625167105419456431433491859984316}{4^{17766}}
\quad (\log_{10}\text{ of the fraction}\approx-2221.46228).
$$

Factorization gives 17,780 distinct square classes and rank 17,766 over $\mathbf F_2$. With primes sampled independently up to $Y$ and $Y\to\infty$, the two vectors of signs on these classes are independent uniform words in the image of the sign map. This follows from the prime number theorem in arithmetic progressions as in the global proof. The 14 independent parity relations involve only 89 coordinates. All other 17,691 coordinates are free and each admits three of the four paired signs. On the 89 coordinates the image has rank 75. Write $D$ for its 14-dimensional orthogonal space. For $u,v\in D$ set $j(u,v)=|\operatorname{supp}(u)\cup\operatorname{supp}(v)|$. The Fourier transform of the indicator of the three allowed two-bit labels equals 3 at zero and $-1$ elsewhere. Orthogonality therefore gives exactly

$$
4^{-14}\sum_{u,v\in D}(-1)^{j(u,v)}3^{89-j(u,v)}
=9625167105419456431433491859984316
$$

allowed pairs of words on these coordinates. The verifier enumerates all $2^{28}$ ordered dual pairs. Multiplying by $3^{17691}$ and dividing by the full $4^{17766}$ pairs gives the stated fraction. [Exact density calculation](quartic_characters.py) · [Distribution of prime signs](pair-count.md#square-classes-and-prime-moduli)

An explicit composite modulus is $M=207{,}551{,}310{,}397{,}200=2^4 3^2 5^2\cdot7\cdot11\cdot17\cdot19\cdot31\cdot37\cdot43\cdot47$. Every count in the same prefix is a nonsquare modulo $M$. A divisor search proves that $M$ is the smallest divisor of $\operatorname{lcm}(1,\ldots,47)$ with this property. At a prime power the verifier tests whether the valuation reaches the exponent and otherwise checks the valuation and the unit residue. Intersecting those conditions gives the exact surviving inputs for a divisor. A branch ends if a survivor passes even the largest available remaining prime powers. Whether any larger input passes this particular modulus remains open. [Divisor search and local criteria](quartic_characters.py)

~~~sh
python3 quartic_characters.py --archive /path/to/pi.zip --oeis /path/to/b380331.txt --exact-density
python3 prime_modulus_pairs.py
python3 prime_modulus_pairs.py --euler
python3 diagonal_trillions.py --grid '/path/to/17(12)18.txt' --silva /path/to/1d14.txt.gz
~~~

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
