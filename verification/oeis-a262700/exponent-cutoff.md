# A finite exponent test for each pair of inputs

Let $x,y\ge2$ and $a=xy$. For every integer $d\ge3$ satisfying
$d\ge16a\log(2a)$, the prime counts satisfy

$$
(a-1)^d < \pi(x^d)\pi(y^d) < a^d.
$$

Thus each pair of inputs in Sun's equation requires only finitely many
exponents to be tested. The same cutoff with $a=B^2$ works for every
pair in $[2,B]^2$. The proof uses a prime-counting inequality already in
Mathlib and has no external prime-gap premise. [Lean proof](ExponentCutoff.lean) ·
[Mathlib's Chebyshev lower bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L814)

For $m\ge7$, Chebyshev gives
$\pi(m)\log m\ge m\log2-\log(m+1)\ge m/4$. The second inequality follows
from $\log(m+1)\le(m/2)\log2$ and $\log2\ge1/2$. The bound on
$\log(m+1)$ starts at $m=7$ and is preserved on passing to $m+1$.
Applying this result at $x^d$ and $y^d$, and using $\log x\log y\le xy$, gives

$$a^d\le 16d^2a\,\pi(x^d)\pi(y^d).$$

Write $t=d/a$. The cutoff implies $t\ge16\log(2a)$ and $t\ge16$.
Here $\log t\le t/4$, as follows by applying $\log u\le u-1$ at $u=t/8$.
Consequently $\log(16d^2a)=\log16+3\log a+2\log t<t$.
Also $\log(a/(a-1))\ge1/a$ by $\log u\ge1-1/u$.
Together these give $16d^2a<(a/(a-1))^d$, which proves the strict lower
bound for the product. The strict upper bound follows from $\pi(m)<m$
for every positive integer $m$.

## Computing below the cutoff

For each unordered pair, the program checks the integer exponents from three
up to the ceiling of the cutoff, with the ceiling itself covered by the theorem.
It accounts for endpoint rounding by taking the ceiling of an outward-rounded
upper bound. The remaining calculation encloses the positive real root
$[\pi(x^d)\pi(y^d)]^{1/d}$ and tests the integers in that enclosure.
[Computation](bounded_inputs.py)

A sieve gives exact counts for arguments up to four million. Up to $10^{19}$
the program uses Büthe's finite-range bounds, followed by Johnston's bound
through $2.169\times10^{25}$. Throughout the higher range Dusart's
Theorem 6.9 (6.7) gives, with $L=\log m$,

$$
\frac1L\left(1+\frac1L+\frac2{L^2}\right)
\le \frac{\pi(m)}m \le
\frac1L\left(1+\frac1L+\frac{2.334}{L^2}\right).
$$

For $m=b^d$, each endpoint for the $d$th root is
$b\exp(\log(\pi(m)/m)/d)$ with the appropriate enclosing ratio substituted.
Evaluating the ratio with interval arithmetic over a block of exponents
therefore encloses every integer exponent in that block. Blocks whose root
interval meets an integer are bisected until they are excluded or reduced
to a single exponent. [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)
· [Johnston, Proposition 3.1](https://link.springer.com/article/10.1007/s11139-022-00616-x)
· [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9)

For a remaining candidate root $z$, the count $u=\pi(x^d)$ must be a divisor
of $z^d$. If $[l_x,h_x]$ and $[l_y,h_y]$ enclose the two counts, such a
divisor must lie in

$$
[\,\max(l_x,\lceil z^d/h_y\rceil),\
   \min(h_x,\lfloor z^d/l_y\rfloor)\,].
$$

The program factors $z$ by trial division and checks the divisor exponents
using integer arithmetic.

For candidates that still have a possible divisor, the calculation evaluates
both counts again. Up to 25 billion it uses an exact sieve on the distinct
floor quotients $\lfloor m/j\rfloor$. Before processing a prime $p$, its
table at $q$ counts integers from 2 to $q$ that survive the smaller primes,
including those primes themselves. For $q\ge p^2$ the update subtracts
the table at $\lfloor q/p\rfloor$ less the table at $p-1$, removing precisely
the composites whose least prime factor is $p$. Entries are processed in
decreasing order. The 14 exact counts used here also agree with Gourdon
and Deleglise–Rivat in primecount 7.10. In the large range the refinement
uses Axler's two rational bounds for $\pi(m)$ with every coefficient rounded
outward. [Exact cross-checks](bounded-exact.csv) · [Axler, Theorems 2 and 3](https://math.colgate.edu/~integers/y34/y34.pdf#page=4)

## Results through 100

All 4,950 unordered pairs $2\le x\le y\le100$ are excluded for **every**
$d\ge3$. The computer-assisted part covers 1,843,189,277 triples $(x,y,d)$
below their cutoffs. Root intervals left 1,633 candidate quadruples.
Divisibility removed 1,598 and the refined bounds or exact counts removed
the remaining 35. A second run at 192 bits used shorter initial exponent
bands and reproduced the same candidate ledger byte for byte. Symmetry
covers the two input orders. [128-bit result](bounded-inputs.json) ·
[192-bit result](bounded-inputs-confirm.json) · [Candidate ledger](bounded-input-candidates.csv)

Using Python with python-flint 0.9.0, run

~~~sh
python3 bounded_inputs.py --max-base 100 --output first.json --ledger first.csv
python3 bounded_inputs.py --max-base 100 --bits 192 --band-divisor 3 --output second.json --ledger second.csv
cmp first.csv second.csv
cmp first.csv bounded-input-candidates.csv
~~~

For a specified positive output root, a further input bound makes both inputs and the exponent finite. [Bounded-root theorem and computation](bounded-roots.md)
