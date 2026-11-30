# Quartic roots that are powers of one prime

For every prime $p$ and positive integer $k$ with $p^k\le100{,}000{,}000$, the equation $\pi(x^4)\pi(y^4)=(p^k)^4$ has no solution in positive integers $x,y$. This covers 5,761,455 primes and 1,404 higher prime powers. The equivalence used to enumerate the cases is proved in Lean. The finite exclusions use prime-count intervals and exact integer computations. [Lean theorem `primePower_root_iff`](QuarticSearch.lean) · [Numerical certificate](prime-power-check.json)

## How the search covers all inputs

Write $z=p^k$. If either input is one, the product is zero. Otherwise order the positive counts as $u\le v$. Every divisor of $p^{4k}$ is a power of $p$, so $u=p^a$ and $v=p^{4k-a}$. Since $\pi(2^4)=6$ and $u\le v$, the smaller exponent satisfies $1\le a\le2k$. Conversely, these two counts at any pair of fourth powers give the required product. In the Lean statement each count is represented by the gap from its indexed prime to the next prime.

The smaller count satisfies $u\le z^2\le 10^{16}$. The certified lower bound for $\pi(25069^4)$ is 10,001,196,327,767,608, so it suffices to enumerate smaller inputs from 2 through 25,068. Monotonicity removes every larger input on this side. [Enumeration and interval code](prime_power_roots.py)

- **Even $a$.** The smaller count would be $m^2$ for a prime power $m=p^{a/2}\le z$. The intervals leave 236 candidate pairs of an input and a square root. The earlier exact computations cover 51. We evaluated the other 185 with Gourdon's algorithm in primecount 9.1. Every exact count misses its candidate square. At the smallest, middle, and largest of the 185 inputs, Deleglise–Rivat in primecount 7.10 independently gave the same count. [Earlier counts](diagonal-exact.csv) · [New exact counts](prime-power-exact.csv)
- **Odd $a$.** For $a=1$, the smaller count is a prime at most $z$ and the exact input prefix already passes $100{,}000{,}000$. For $a\ge3$, necessarily $k\ge2$ and $p\le10{,}000$. For each such prime let $K$ be the largest integer with $p^K\le100{,}000{,}000$. Testing $a=3,5,\ldots,2K-1$ produces 1,404 possible values $p^a$. None lies in any eligible smaller-input interval. Twelve smaller inputs have an eligible prime count with $a=1$. They give 13 possible partner counts because $p=1229$ permits both $k=1$ and $k=2$. [Exact prefix](prefix.csv) · [All 13 interval certificates](prime-power-check.json)

For each of the 13 required partner counts $v$, the certificate records consecutive integers $b,b+1$ and proves $\pi(b^4)<v<\pi((b+1)^4)$. By monotonicity, every positive partner input misses $v$. For instance, $p=1229$ and $k=1$ require $v=1{,}856{,}331{,}989$. The exact counts at $456^4$ and $457^4$ are 1,844,351,794 and 1,859,887,439.

The interval calculations below $2.169\times10^{25}$ use Büthe and Johnston. Two partner brackets extend beyond that cutoff. For $1\le\log n\le70.6$, Fiori, Kadiri and Swidinsky bound $|\pi(n)-\operatorname{Li}(n)|$ by $\sqrt n\log n$. Their error is normalized by $n/\log n$ in Table 7. We use two more units to cover the difference between the two conventions for the logarithmic integral. [Earlier interval proof](zero-screen.md) · [Fiori, Kadiri and Swidinsky, Corollary 24 and Table 7](https://arxiv.org/pdf/2206.12557#page=19)

## Unequal counts through one trillion

If $z=p^k\le10^{12}$ and the two prime counts differ, reordering the inputs makes $a<2k$. The converse holds too. When $a<2k$, the exponents $a$ and $4k-a$ are unequal, so two attained counts give a solution with unequal factors. Lean proves this strict version in `unequal_primePower_root_iff`. Consequently, the sole possible kind of solution at these roots has $\pi(x^4)=\pi(y^4)=z^2$. An occurrence of a single such square count would give a solution by taking both inputs equal. [Formal equivalences](QuarticSearch.lean) · [Unequal-count certificate](prime-power-unequal.json)

The exact prefix ends at $\pi(2341^4)=1{,}001{,}200{,}523{,}719>10^{12}$, so it covers every smaller count with $a=1$. For $2\le a<2k$, we enumerate primes $p\le10^6$ and all exponents from 2 through $2K-1$, where $p^K\le10^{12}<p^{K+1}$. This gives 160,140 possible higher powers. The exact prefix and the interval tests together leave 120 possibilities on the smaller side, including 98 primes, 21 possible cubes, and one possible fifth power. Across all eligible $k$ they impose 128 partner tests. Each target lies strictly between the counts at two consecutive inputs. Thus every unequal pair is excluded. Some smaller-side intervals can contain a power even if the actual count misses it. Testing every partner in that case preserves completeness.

The first search brackets each smaller target by monotonicity. The independent search visits every smaller input until the lower endpoint for $\pi(2763350^4)$ exceeds $10^{24}$. It verifies that the count intervals are disjoint and looks up each power in that table. Both searches record the same 128 pairs of consecutive partner inputs. At 176 and 192 bits the integer endpoints agree. A 128-bit calculation also excluded all 128 partners, with wider outward rounding for six pairs. Their largest upper input is 41,986,017,990. Beyond $\log n=70.6$ we use the uniform normalized error at most $3\times10^{-12}$ from the $\log x_1=70$ row of Table 4, which applies to every $n\ge e^{70}$. The confirmation run also checked all 232 partner endpoints with $\log n\ge58$ at 256 bits using the tabulated constants for 58 and 70 and the logarithmic integral starting at 2. [Fiori, Kadiri and Swidinsky, Corollary 8 and Table 4](https://arxiv.org/pdf/2206.12557#page=18)

## Reproduction

Use Python with python-flint 0.9.0. The first run tests which candidate powers fall inside each input interval. The second uses trial division for primality and prime powers, a separate implementation of the interval bounds, and a binary search for each candidate power in the table of input intervals. The 100-million certificate reproduces at 128 and 192 bits. The trillion-root calculation uses 176 bits for the first run to keep rounding below one unit in the largest counts.

~~~sh
python3 prime_power_roots.py --ledger prime-power-exact.csv --output first.json
python3 prime_power_roots.py --confirm --bits 192 --ledger prime-power-exact.csv --output second.json
cmp first.json second.json
cmp first.json prime-power-check.json
python3 prime_power_roots.py --unequal-only --limit 1000000000000 --bits 176 --output unequal.json
python3 prime_power_roots.py --unequal-only --limit 1000000000000 --bits 192 --confirm --output unequal-confirm.json
cmp unequal.json unequal-confirm.json
cmp unequal.json prime-power-unequal.json
~~~

To recompute all 185 new exact counts, add `--primecount /path/to/primecount-9.1 --workers 3` to the first command. To reproduce the three cross-checks, run primecount 7.10 with `--deleglise-rivat` at the fourth powers of 7,812, 15,068, and 24,970. The number of primes in this range is also reproduced by `primecount 100000000`. Unique prime factorization makes the higher prime powers distinct. [primecount](https://github.com/kimwalisch/primecount)
