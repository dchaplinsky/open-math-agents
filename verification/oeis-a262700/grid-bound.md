# Prime-count bounds from additional Hardy Z sign changes

The earlier quartic calculation used all 2,001,052 positive zeta zeros below $U=1{,}132{,}491$. Above $U$ it charged each zero its largest possible contribution to the explicit formula. For the candidates in Sun's equation we can recover much of the signed sum by bracketing additional zeros. The calculation allows any number of missed zeros. It uses their exact count in each segment to bound the missing contribution. [Earlier explicit formula](zero-screen.md) · [Partial-summation bound](integrated-bound.md)

## Certifying a zero bracket

Put $S=2^{14}$. At a grid point $t=q/S$ we compute an integer enclosure for the real Hardy function $Z(t)=e^{i\vartheta(t)}\zeta(1/2+it)$. An interval with strictly opposite endpoint signs contains a zero. Every retained interval lies strictly within its segment and its interior and endpoints are disjoint from the others.

Write $a=\sqrt{t/(2\pi)}$, $N=\lfloor a\rfloor$, and $p=a-N$. Gabcke's Riemann–Siegel formula with its first correction gives, for $t\ge200$,

$$
Z(t)=2\sum_{m=1}^{N}\frac{\cos(\vartheta(t)-t\log m)}{\sqrt m}
+\frac{(-1)^{N-1}}{\sqrt a}\,
\frac{\cos(2\pi(p^2-p-1/16))}{\cos(2\pi p)}+R_0(t),
\qquad |R_0(t)|<0.127t^{-3/4}.
$$

For an interval calculation of the correction, set $v=\min(p,1-p)$ and $\operatorname{sinc}_\pi(x)=\sin(\pi x)/(\pi x)$, with its continuous value at zero. The quotient equals

$$
(3/4-v)\frac{\operatorname{sinc}_\pi(2(v-1/4)(v-3/4))}
{\operatorname{sinc}_\pi(2(v-1/4))}.
$$

This follows by factoring $p^2-p+3/16$. The denominator in the last expression stays positive for $0\le v\le1/2$. Arb encloses the correction over each short block. Blocks on which it cannot certify a constant $N$, or a correction of absolute value below one, contribute no brackets. [Gabcke, introduction, equations (1), (6) and (8)](https://d-nb.info/1072293277/34)

## Bounding the fixed-point arithmetic

The phase is $\vartheta(t)=\operatorname{Im}\log\Gamma(1/4+it/2)-t\log(\pi)/2$. Arb evaluates it at the two ends and midpoint of each block of width $W$. In the polygamma series, the absolute value of $\psi^{(2)}(1/4+it/2)$ is bounded by twice the sum of $[(j+1/4)^2+(t/2)^2]^{-3/2}$ over $j\ge0$. The first summand plus the integral bounds this sum by $8/t^3+4/t^2$. Differentiating the phase three times gives $|\vartheta'''(t)|\le2/t^3+1/t^2<2/t^2$. Quadratic interpolation therefore has error at most $W^3/(3U^2)$ radians throughout the block. This also covers a shorter final block. [Polygamma series](https://dlmf.nist.gov/5.15)

Each polynomial coefficient, in grid ticks and $2^{64}$ units per turn, differs from its stored integer by less than two units. The same bound holds for the coefficient $2^{64}\log(m)/(2\pi S)$. For a common height ceiling $V$ and $M=WS$, the resulting additional phase error is at most

$$2\pi\,2(1+M+M^2+VS)/2^{64}.$$

The C routine uses unsigned 64-bit arithmetic for phases, giving exact reduction modulo one turn. It interpolates between adjacent entries of an Arb-certified cosine table with $B=2^{14}$ bins. Truncating the interpolation fraction to eight bits costs at most $2\pi/(256B)$. Linear interpolation of cosine costs at most $(2\pi/B)^2/8$, and table rounding costs at most $2/2^{22}$. If $e$ is the sum of these three errors and the two phase errors above, the error in the full trigonometric sum is at most

$$
2(2\sqrt{N_{\max}})e+
\frac{4N_{\max}}{2^{25}}\left(1+\frac{2}{2^{22}}\right).
$$

Here $\sum_{m\le N}m^{-1/2}\le2\sqrt{N_{\max}}$ and each stored reciprocal square root has error below $2/2^{25}$. The integer sum is in units of $2^{-54}$. The program checks a bound on the sum of the absolute integer summands and the correction before using a signed 64-bit accumulator. The final radius includes the correction interval and Gabcke's remainder.

A cubic interpolant and an optional secant step propose a bracket center. Acceptance uses strict integer sign tests at both endpoints. The published scan uses eight samples per unit height. Closely spaced zeros can escape this test. FLINT supplies the exact total $N(b)-N(a)$ in every segment $(a,b]$. Once $K$ disjoint sign changes have been identified we charge every one of the remaining $N(b)-N(a)-K$ zeros its full possible contribution. The finite verification of the real parts applies at these heights. [Portable integer sign checks](grid_signs.c) · [Arb bounds and segment counts](grid_zeros.py) · [Platt and Trudgian](https://arxiv.org/abs/2004.09765)

## From brackets to the quartic prime counts

For each $n=y^4$ set $s=y^2$ and $L=\log n$. A bracket of radius $r$ about $m$ contributes a term close to $2s\sin(Lm)/m$ to the conjugate-paired sum $2\operatorname{Re}[(n^{1/2+i\gamma}-1)/(1/2+i\gamma)]$. Replacing the denominator and the constant numerator term costs at most $s/\gamma^2+2/\gamma$. Replacing the ordinate by its bracket center in the sine costs at most $Lr$ before weighting.

In a segment $(a,b]$ with $K$ brackets, $\sum 1/\gamma\le K/a$ and $\sum 1/\gamma^2\le K/a^2$ for one zero chosen from each bracket. Replacing each reciprocal by the rounded-down center weight costs at most $r/a^2+2^{-40}$. The sine lookup uses an independently certified Arb table. Its additional error per sine is bounded by $2\pi(1/B'+2VS/2^{64})+2/2^{20}$ for $B'$ sine bins. Each missing zero contributes at most $2(s+1)/a$ in absolute value. The code applies these bounds before combining the result with the earlier low-zero sum.

The resulting interval encloses the entire unweighted sum below $V$, and an upper bound on the sum of all reciprocal ordinates is available at the same time. The existing smoothed explicit formula then uses $V$ as its cutoff. The conversion from $\psi(n)$ to $\pi(n)$ uses the integrated partial-summation bound. [Prime-count enclosure](grid_enclosures.py) · [Original smoothed-formula implementation](zero_screen.py)

## Results

The scan enclosed 99,076,598 distinct sign changes among 101,373,302 zeros in the height interval $(1{,}132{,}491,44{,}000{,}000]$. The remaining 2,296,704 zeros each received the full absolute error allowance for their segment. Across 1,311 segments, FLINT checked opposite signs at both endpoints of 11,799 sampled brackets. A second sample compared the fixed-point interval with a direct 192-bit FLINT evaluation at 23,598 endpoints and midpoints. At its 7,866 midpoints a Python sum using arbitrary-size integers also reproduced the C result exactly. [Segment certificates and hashes](grid-zero-certificates) · [Direct value checks](grid-audit.json)

Both enclosures excluded the same 28 of the original 48 triples. They used the same sign-changing brackets and separate low-zero sums, sine tables, precisions, and integration partitions. Four exclusions were new among the 16 previously unresolved triples. Each distance below is the smaller margin from the two enclosures. [First enclosure](grid-intervals.csv) · [Second enclosure](grid-confirm.csv)

| Root $z$ | Smaller input $x$ | Larger input $y$ | Position of the required count | Minimum distance to the interval |
| ---: | ---: | ---: | --- | ---: |
| 402,006 | 2 | 692,300 | Above the upper endpoint | 9,288,218,601 |
| 689,784 | 4 | 685,702 | Above the upper endpoint | 68,623,042,564 |
| 735,996 | 2 | 1,282,021 | Above the upper endpoint | 322,394,292,326 |
| 844,095 | 11 | 348,843 | Below the lower endpoint | 27,554,740,767 |

At the previous boundary $z=402{,}006$, the product would require $\pi(692300^4)=4{,}352{,}902{,}001{,}049{,}801{,}888{,}216$. The first enclosure has upper endpoint $4{,}352{,}902{,}001{,}040{,}513{,}669{,}615$.

An exact Gourdon count in primecount 9.1 gives $\pi(245517^4)=74{,}728{,}191{,}760{,}706{,}777{,}725$, which is 5,625,019,150 below the value required at $z=598{,}325$. Together the five new exclusions rule out every positive quartic root through 416,009 for all inputs. At that stage 11 triples through one million remained, starting at $(z,x,y)=(416010,6,289550)$. [Exact counts](additional-exact.csv) · [Remaining triples](remaining-products.csv)

## Reproduction

From this directory, use Python with python-flint 0.9.0, a C99 compiler, and about 0.8 GB for the temporary binary files of bracket centers. Each center uses eight little-endian bytes. Each certificate records the SHA-256 digest of every segment file. The calculation starts from the published ordinate table for the low zeros. The certificate program verifies every proposed bracket in that table. [Low-zero verification](zero-screen.md)

```sh
mkdir -p work
curl -fL https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros6.gz -o work/zeros6.gz
cc -std=c99 -O3 -fPIC -shared grid_signs.c -o grid_signs.so
python3 certify_zeros.py --table work/zeros6.gz --workers 4 --output work/low-certificate.json
cmp work/low-certificate.json zero-certificate.json
python3 grid_enclosures.py base --certificate work/low-certificate.json --screen screen.json --table work/zeros6.gz --output work/base.json
python3 grid_enclosures.py base --certificate work/low-certificate.json --screen screen.json --table work/zeros6.gz --bits 208 --bin-bits 15 --shift 88 --output work/base-confirm.json
cmp work/base.json grid-low.json
cmp work/base-confirm.json grid-low-confirm.json

python3 grid_zeros.py --start 1132491 --stop 5000000 --radius 16 --workers 4 --output work/band5
python3 grid_zeros.py --start 5000000 --stop 16000000 --radius 16 --workers 4 --output work/band16
python3 grid_zeros.py --start 16000000 --stop 32000000 --radius 16 --workers 4 --output work/band32
python3 grid_zeros.py --start 32000000 --stop 36194304 --bound-height 44000000 --radius 16 --workers 4 --output work/band44lo
python3 grid_zeros.py --start 36194304 --stop 44000000 --radius 16 --workers 4 --output work/band44hi
set -- work/band5/certificate.json work/band16/certificate.json work/band32/certificate.json work/band44lo/certificate.json work/band44hi/certificate.json
python3 grid_enclosures.py enclose --certificates "$@" --base work/base.json --workers 4 --output work/intervals.csv
python3 grid_enclosures.py enclose --certificates "$@" --base work/base-confirm.json --bits 208 --bin-bits 13 --kernel-bins 192 --partition 11 --workers 4 --output work/confirm.csv
python3 audit_grid.py --certificates "$@" --workers 4 --output work/audit.json
cmp work/intervals.csv grid-intervals.csv
cmp work/confirm.csv grid-confirm.csv
cmp work/audit.json grid-audit.json
python3 check_candidates.py
```

The following command reproduces the new exact count using primecount 9.1 with 128-bit input support.

```sh
primecount 3633509291129438149521 --gourdon
```
