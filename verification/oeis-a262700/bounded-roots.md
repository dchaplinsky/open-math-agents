# All exponents for a bounded output root

Let $\pi(m)$ be the number of primes at most $m$. Fix a positive integer $Z$. A solution of $\pi(x^d)\pi(y^d)=z^d$ with $1\le z\le Z$ and $d\ge3$ has $x,y\ge2$. Write $a=xy$. The following necessary conditions bound both the arguments and the exponent.

$$
a^3\le36 Z^3\log^2a,\qquad a^2\le36z^3,\qquad d<1152z^3 .
$$

In Lean, `bounded_root_search_iff` proves that a finite Boolean search returns true exactly when such a solution exists at the prescribed root. The search orders the inputs and bounds them by integer square roots and division. The exponent bound $d<16a\log(2a)$ is sharper when the inputs are known. [Lean proof](ExponentCutoff.lean) · [Fixed-input cutoff](exponent-cutoff.md)

## Proof of the input bounds

Chebyshev gives $\pi(x^d)\ge x^d/(4d\log x)$ and the same estimate for $y$. Multiply the estimates and use $4\log x\log y\le\log^2(xy)$. A solution then satisfies

$$
q^d\le4d^2\log^2a,\qquad q=a/Z .
$$

For $k\ge3$ with $k(q-1)\ge3$, the ratio $(j+1)^2/j^2$ is at most $1+3/j\le q$ for every $j\ge k$. Thus $q^k>4k^2\log^2a$ rules out every $d\ge k$. If $q^3>36\log^2a$, then $q>2$ since $a\ge4$, and this criterion at $k=3$ rules out the alleged solution. This proves the first inequality.

For the integer bound, take $Z=z$. The elementary inequality $\log a\le\sqrt a$ follows from $\log(\sqrt a/2)\le\sqrt a/2-1$ and $\log2<1$. Dividing $a^3\le36z^3\log^2a$ by $a$ gives $a^2\le36z^3$. Combining that with $d<16a\log(2a)\le32a^2$ gives the exponent bound. The project's odd-prime reduction uses the integer input bound in both its diagonal and distinct-input hypotheses. [Submission](https://github.com/lefttosolve2/open-math-agents/pull/156922)

For a practical bound, choose an integer $A\ge4$ with $36Z^3\log^2A<A^3$. Then every solution has $a<A$. Indeed, for $a\ge A$ write $r=a/A$. The inequalities $\log r\le r-1$ and $\log A\ge1$ give $\log a\le r\log A$. It would follow that $a^3<r^2 A^3\le a^3$.

## How the computation covers the infinite ranges

The program orders the inputs, enumerates all $2\le x\le y$ with $xy<A$, and reuses the archived certificate for pairs with $y\le100$. For $a>Z$, it tests the earlier growth criterion with outward-rounded logarithms to determine an exponent beyond which every candidate root exceeds $Z$. For every pair it also applies the fixed-input exponent cutoff. Thus removing all exponents above either applicable cutoff is justified independently of the numerical interval search. [Search program](root_search.py) · [Earlier bounded-input computation](exponent-cutoff.md)

For exponents below the cutoffs the program encloses the $d$th root of the product in Arb, discards intervals that contain no integer in $[1,Z]$, and bisects exponent ranges when needed. For each remaining quadruple it tests the divisors of $z^d$ against rigorous bounds for both counts. The last cases use refined bounds, the exact quartic table, or agreement of the Gourdon and Deleglise–Rivat prime-counting algorithms. [Enclosures and divisor tests](bounded_inputs.py) · [Exact quartic counts](prefix.csv) · [primecount](https://github.com/kimwalisch/primecount)

## Results through 5,000

Every positive root through **5,000** is excluded for every integer exponent $d\ge3$ and every pair of positive inputs. The main run takes $A=85,000$, as certified in Lean. Of 404,088 unordered pairs below this product bound, 4,950 have the earlier all-exponent certificate. The search covered 5,258,782,875 further triples below their applicable exponent cutoffs.

The first intervals left 45,006 quadruples. Divisibility excluded 44,824, refined bounds and quotient sieving excluded 148, the exact quartic table excluded 1, and two prime-counting algorithms excluded 33. For example, $z=836$ at $(x,y,d)=(3,872,4)$ would require $\pi(872^4)=22,202,528,128$ because $\pi(81)=22$. The exact value is $22,202,535,522$. [Candidate ledger](bounded-root-candidates.csv) · [Exact quartic table](prefix.csv)

The 128-bit and 192-bit computations used different exponent partitions. A third run used 160 bits, a third partition, a larger product limit of 90,000, and primecount 7.10 in place of 9.1. All three candidate ledgers are byte-for-byte identical. Lean verifies the reductions and the finite decision criterion. The numerical classifications use interval arithmetic, integer divisibility, and exact prime counts. [128-bit run](bounded-roots.json) · [192-bit run](bounded-roots-confirm.json) · [160-bit run](bounded-roots-cross.json)

Using Python with python-flint 0.9.0 and the indicated releases of primecount, run

~~~sh
python3 root_search.py --max-root 5000 --product-cut 85000 --prior bounded-inputs.json --primecount /path/to/primecount-9.1 --output first.json --ledger first.csv
python3 root_search.py --max-root 5000 --product-cut 85000 --bits 192 --band-divisor 3 --prior bounded-inputs.json --primecount /path/to/primecount-9.1 --output second.json --ledger second.csv
python3 root_search.py --max-root 5000 --product-cut 90000 --bits 160 --band-divisor 2 --prior bounded-inputs.json --primecount /path/to/primecount-7.10 --output third.json --ledger third.csv
cmp first.csv second.csv
cmp first.csv third.csv
cmp first.csv bounded-root-candidates.csv
~~~
