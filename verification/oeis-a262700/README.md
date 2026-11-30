# Fourth-power products of prime counts

Let π(n) count primes at most n. For integers x,y ≥ 2, the quartic case of Sun's
problem asks whether π(x⁴)π(y⁴) can ever be a fourth power. The following partial
results accompany the [proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/153704).

| Question | Result |
| --- | --- |
| Can π(y⁴) be m² for 1 ≤ m ≤ 10,000,000? | Every such m is excluded, for all y ≥ 2. |
| Can π(x⁴)π(y⁴) be z⁴ for 1 ≤ z ≤ 57,467? | Every such z is excluded, for all x,y ≥ 2. |
| What remains for z ≤ 1,000,000? | Exactly 47 candidate triples still need an exact test. Their z values are distinct. The least is (z,x,y) = (57,468, 2, 95,009). [Candidate table](remaining-products.csv) |
| How many y can work for a fixed x? | Their proportion among the integers through N tends to zero as N → ∞. The general existence question remains open. |

## Finite search

Order the inputs so that u = π(x⁴) ≤ v = π(y⁴). If uv = z⁴ and z ≤ Z, then u ≤ Z².
For Z = 1,000,000 the exact count π(2341⁴) = 1,001,200,523,719 exceeds Z².
Thus x is smaller than 2341 regardless of y. For each prime power pᵉ exactly
dividing u, the root z must be divisible by p raised to the ceiling of e/4.
Multiplying these divisors gives b. Each multiple z of b between √u and Z forces
one possible value v = z⁴/u. This enumerates 445,063 distinct v.

With primes numbered from p₁ = 2, v occurs as π(y⁴) exactly when the interval
[pᵥ, pᵥ₊₁) contains a fourth power. The finite search equivalence and the monotone
stopping criterion are checked in [QuarticSearch.lean](QuarticSearch.lean).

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

For the square question, the interval at y = 7679 already lies wholly above 10¹⁴.
The prefix has no square counts. For the other inputs the enclosures left 879
possible squares. We evaluated all 879 using Gourdon and Deleglise–Rivat in
primecount 7.10. The two methods agreed at every input and every value differed
from the proposed square. The finite classifications use software computation.
The Lean files verify the mathematical search criteria. [Exact square checks](diagonal-exact.csv)

## Partner inputs of density zero

Fix a positive integer u, for instance π(x⁴) at any fixed x ≥ 2. For all sufficiently
large y there is a prime between y⁴ and (y+1)⁴. Indeed, the short interval guaranteed by
Baker, Harman and Pintz at t = (y+1)⁴ has length $t^{0.525}$, which is eventually smaller
than (y+1)⁴ − y⁴. Thus y ↦ π(y⁴) increases strictly beyond some A.
[Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1)

For A ≤ y ≤ N with uπ(y⁴) = z⁴, distinct y give distinct nonnegative z, and
each z is at most $(u\pi(N^4))^{1/4}$. Chebyshev's upper bound gives
π(N⁴) = O(N⁴/log N). Consequently the number of partner inputs through N is
$O_u(N/(\log N)^{1/4})$, and their proportion tends to zero. Lean checks the finite
cardinality bound and the density conclusion from the published prime-interval
theorem, which appears explicitly as a hypothesis. [FixedInput.lean](FixedInput.lean)

## Reproduce the results

Use Python with python-flint 0.9.0, GNU coreutils (for `factor`), and a primecount
executable with 128-bit input support. The exact checks here used version 7.10.
Run the commands in this directory. The two prime counts at 80,433⁴ are the
most expensive individual checks. [primecount](https://github.com/kimwalisch/primecount)
· [Arb real interval functions](https://python-flint.readthedocs.io/en/latest/arb.html)

```sh
python3 screen.py --prefix prefix.csv --output reproduced-screen.json
python3 resolve.py reproduced-screen.json reproduced-diagonal.csv --kind square --max-y 7678 --workers 2
python3 audit.py --prefix prefix.csv --screen reproduced-screen.json --ledger reproduced-diagonal.csv --first first-product-exact.json
primecount 41854009591227965121 --gourdon --threads=4
primecount 41854009591227965121 --deleglise-rivat --threads=4
```

To reconstruct the supplied prefix from both prime-counting methods, use
`python3 make_prefix.py reproduced-prefix.csv`. Its SHA-256 digest is
`1c9dc8260292208236a4ffda1a3ca74184b9baa3e7d4a33adfa7035e60d3a108`.
[Original screen and candidate values](screen.json)

The Lean checks use Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From the project's pinned
formal-conjectures checkout, run `lake env lean -DwarningAsError=true` with the
absolute path to each Lean file. Each axiom audit lists only `propext`,
`Classical.choice`, and `Quot.sound`.
