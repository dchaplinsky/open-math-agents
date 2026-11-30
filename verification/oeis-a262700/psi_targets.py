"""Locate the Chebyshev deviations required by proposed square counts using convergent zero differences."""

import argparse
from bisect import bisect_right
from fractions import Fraction
import json
from math import factorial
from pathlib import Path

from flint import acb, arb, ctx, fmpz

from certify_zeros import RADIUS, SCALE, read_centers
from grid_zeros import integral
from prime_count_bits import prime_sieve
from prime_power_bits import LARGE_COUNTS, integer_root
from prime_power_windows import verify_primitive
from ten_billion_input import reciprocal_square_bound

BASE = Path(__file__).resolve().parent
HEIGHT = 65_536
UNIT = 10**12
CASES = (16,30,629734,2503191,10**10)


def scaled_enclosure(interval, unit):
    scaled = interval*unit
    return [integral(scaled.lower().floor()), integral(scaled.upper().ceil())]


def small_pi_table():
    return [p for p,flag in enumerate(prime_sieve(5_000_000)) if flag]


def correction(x, small_primes, special, independent):
    n = x**4
    total = Fraction()
    for j in range(2,n.bit_length()):
        v = integer_root(n,j) if independent else int(fmpz(n).root(j))
        assert v**j <= n < (v+1)**j
        if v <= 5_000_000:
            count = bisect_right(small_primes,v)
            assert special.get(v,count)==count
        else:
            count = special[v]
            assert count > 0
        total += Fraction(count,j)
    return arb(total.numerator)/total.denominator


def low_term(g, rho, L, order, horner):
    z = rho*L
    v = 1/z
    if horner:
        # The polynomial is evaluated by Horner's rule.
        polynomial = acb(factorial(order-1))
        for j in range(order-1,1,-1):
            polynomial = factorial(j-1) + v*polynomial
        polynomial *= v*v
        sine,cosine = (g*L).sin_cos()
        term = cosine*polynomial.real-sine*polynomial.imag
    else:
        polynomial = sum((factorial(j-1)*v**j for j in range(2,order+1)),acb(0))
        term = ((acb(0,g*L)).exp()*polynomial).real
    return -2*L*term


def ordinate_sum(table, bits):
    ctx.prec = bits
    verify_primitive()
    centers = read_centers(table)
    number = integral(arb(HEIGHT).zeta_nzeros())
    assert centers[number-1]+RADIUS < HEIGHT*SCALE < centers[number]-RADIUS
    logs = [(4*arb(x).log() if bits==224 else arb(x**4).log()) for x in CASES]
    acc = [arb(0) for _ in CASES]
    order = 6 if bits==224 else 4
    used = centers[:number]
    for g0 in (reversed(used) if bits==224 else used):
        g = arb(g0,RADIUS)/SCALE
        rho = acb(arb(1)/2,g)
        for i,L in enumerate(logs):
            acc[i] += low_term(g,rho,L,order,bits==224)
    tail = reciprocal_square_bound(arb(HEIGHT),arb(28)/100)
    output = {}
    for x,L,s in zip(CASES,logs,acc):
        q = arb(x*x)
        t = arb(x**4)
        # Horizontal integration of exp(z)/z gives an inverse-power-square tail.
        error = tail/L + arb(factorial(order))/(20*14**(order-1)*L**order)
        center = ((2*arb.pi()).log()-arb(2).log()*L)/q + s
        bound = (center-error-1/(q*t*t)).union(center+error)
        output[str(x)] = scaled_enclosure(bound,UNIT)
    return number, output


def outcomes(directory, sums, bits):
    ctx.prec = bits
    small = small_pi_table()
    special = {int(v):p for v,p in json.loads((directory/'slope-zero-certificate.json').read_text())['small_prime_counts'].items()}
    assert all(special.setdefault(v,p)==p for v,p in LARGE_COUNTS.items())
    legacy=json.loads((directory/'triangular-window.json').read_text())
    large=json.loads((directory/'slope-zero-certificate.json').read_text())['result']['large_windows']
    cases = {}
    for x in CASES:
        q,t = arb(x*x), arb(x**4)
        L=4*arb(x).log() if bits==224 else t.log()
        main=L.ei() if bits==224 else t.li()
        lower,upper=sums[str(x)]
        k=(arb(lower)/UNIT).union(arb(upper)/UNIT)
        C=correction(x,small,special,bits==224)
        if x in (16,30):
            # One integer is a prime power, the other has several prime factors.
            n=x**4
            primes=small[:bisect_right(small,n)]
            psi=arb(0)
            for p in primes:
                v=p
                while v<=n:
                    psi+=arb(p).log()
                    v*=p
            true_k=(len(primes)+C-main)*L/q-(psi-t)/q
            assert arb(lower)/UNIT < true_k and true_k < arb(upper)/UNIT
            continue
        if x==10**10:
            first,last=legacy['224' if bits==224 else '192']['result']['roots']
        else:
            first,last=large[int(x==2503191)]['224' if bits==224 else '192']['roots']
        targets={}
        for m in range(first,last+1):
            value=(m*m+C-main)*L/q-k
            targets[str(m)]=scaled_enclosure(value,10**8)
        cases[str(x)]=targets
    return cases


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled to verify the certificate.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zero-table',type=Path)
    parser.add_argument('--source',type=Path,default=BASE)
    parser.add_argument('--write',type=Path)
    args=parser.parse_args()
    file=args.source/'psi-targets.json'
    record={} if args.write else json.loads(file.read_text())
    if args.write and not args.zero_table:
        parser.error('A zero table is required to generate the certificate')
    for bits in (160,224):
        key=str(bits)
        if args.zero_table:
            count,sums=ordinate_sum(args.zero_table,bits)
            if args.write:
                record[key]={'zero_count':count,'normalized_corrections':sums}
            else:
                assert record[key]['zero_count']==count and record[key]['normalized_corrections']==sums
        sums=record[key]['normalized_corrections']
        windows=outcomes(args.source,sums,bits)
        if args.write:record[key]['required_psi_times_100000000']=windows
        else:assert record[key]['required_psi_times_100000000']==windows
        last=windows['2503191'][str(907397**2)]
        anchor=windows[str(10**10)]
        below=max(r[1] for r in anchor.values() if r[1]<0)
        above=min(r[0] for r in anchor.values() if r[0]>0)
        widths=[b-a for a,b in anchor.values()]
        assert below<0<above and len(anchor)==26
        print(bits, 'large prime-square target',last,'ten-billion gap',below,above,'maximum width',max(widths),flush=True)
    if args.write:
        args.write.write_text(json.dumps(record,indent=2)+'\n')
