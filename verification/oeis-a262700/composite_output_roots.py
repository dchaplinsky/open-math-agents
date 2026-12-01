"""Screen all p^k <= one trillion with p prime and k >= 2 as quartic output roots."""

import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess

from flint import arb, ctx, fmpz

from audit import enclosure
from power_output_roots import count_interval, lower_input
from prime_power_bits import integer_root
from prime_count_bits import prime_sieve
from screen import count_bounds


BASE = Path(__file__).resolve().parent
LIMIT = 10**12
PREVIOUS = 10**8
EVIDENCE = BASE/'composite-output-certificate.json'


def johnston_interval(x, independent):
    """Apply Johnston's finite bound, allowing both logarithmic-integral conventions."""
    if not 2657 <= x**4 <= 1101 * 10**23:
        raise ValueError(f'The fourth power at {x} is outside Johnston’s finite range')
    lower, upper = count_interval(x, independent)
    return lower - 2, upper + 2


def prime_powers(independent):
    limit = isqrt(LIMIT)
    if independent:
        primes = (p for p in range(2,limit+1) if fmpz(p).is_prime())
    else:
        primes = (p for p,flag in enumerate(prime_sieve(limit)) if flag)
    powers = []
    for p in primes:
        m = p*p
        exponent = 2
        while m <= LIMIT:
            powers.append((m,p,exponent))
            m *= p
            exponent += 1
    return sorted(powers)


def analytic_screen(independent=False):
    ctx.prec = 192 if independent else 128
    powers = prime_powers(independent)
    digest = sha256()
    broad = []
    residual = []
    low = 0
    for m,p,e in powers:
        if m <= PREVIOUS:
            low += 1
            continue
        square = m*m
        u = lower_input(arb(square), independent)
        digest.update(m.to_bytes(8,'big') + u.to_bytes(8,'big'))
        left, right = johnston_interval(u,independent), johnston_interval(u+1,independent)
        if left[1] < square and right[0] > square:
            continue
        if not (johnston_interval(u-1,independent)[1] < square and
                johnston_interval(u+2,independent)[0] > square):
            raise ArithmeticError(f'The outer input bracket failed at {m}')
        for x,(lo,hi) in ((u,left),(u+1,right)):
            if hi < square or lo > square:
                continue
            case = [m,p,e,x]
            broad.append(case)
            if x**4 <= 2169*10**22:
                bounds = count_bounds(x)
                if bounds != enclosure(x):
                    raise ArithmeticError(f'Finite bounds disagree at {x}')
                if square < bounds[0] or square > bounds[1]:
                    continue
            residual.append(case)
    return {'distinct_roots':len(powers), 'previous':low, 'bracket_sha256':digest.hexdigest(),
            'schoenfeld_candidates':broad, 'after_finite_bounds':residual}


def verify(independent, gourdon=None, parity_binary=None):
    certificate = json.loads(EVIDENCE.read_text())
    result = analytic_screen(independent)
    if result != certificate['analytic']:
        raise ArithmeticError('The analytic candidate list did not reproduce')
    exact = {int(x):n for x,n in certificate['exact_counts'].items()}
    parity = {int(x):v for x,v in certificate['parities'].items()}
    for key, rows in certificate.get('corrections', {}).items():
        n = int(key)**4
        assert [j for j,_,_ in rows] == list(range(2,n.bit_length()))
        seen = {}
        for j,r,pi in rows:
            assert r == integer_root(n,j) == int(fmpz(n).root(j))
            assert r**j <= n < (r+1)**j and 0 <= pi <= r and seen.setdefault(r,pi) == pi
        if int(key)==2_503_191:
            assert len(seen)==32 and sum(row[2] for row in rows)==220_432_632_477
        if gourdon:
            for r,pi in seen.items():
                assert int(subprocess.check_output([gourdon,str(r),'--gourdon','--threads=1']))==pi
    for key, bits in certificate.get('partitioned_parities', {}).items():
        x = int(key)
        if (len(bits) != {629734:16,2503191:32}[x] or any(v not in (0, 1) for v in bits)
                or sum(bits)%2 != parity[x]):
            raise ArithmeticError(f'The parity components disagree at {x}')
        if x == 629734:
            lo,hi = enclosure(x) if independent else count_bounds(x)
            first,last = isqrt(lo-1)+1,isqrt(hi)
            assert (first,last)==(54787360482,54787360496)
            assert sum(m%2==parity[x] for m in range(first,last+1))==8
        else:
            slopes = json.loads((BASE/'slope-zero-certificate.json').read_text())
            idx = [case['x'] for case in slopes['prime_squares']].index(x)
            spans = slopes['result']['large_windows'][idx]
            for span in spans.values():
                lo,hi=span['prime_count']
                first,last=isqrt(lo-1)+1,isqrt(hi)
                assert (first,last)==(823369315605,823369315615)
                assert sum(m%2==parity[x] for m in range(first,last+1))==6
        if parity_binary:
            for i, expected in enumerate(bits):
                out = subprocess.check_output([parity_binary, str(x**4), str(i), str(len(bits))])
                if int(out) != expected:
                    raise ArithmeticError(f'The independent component {i} changed at {x}')
    xs = {case[3] for case in result['after_finite_bounds']}
    if not exact.keys() <= xs or not parity.keys() <= xs:
        raise ArithmeticError('Extraneous count or parity')
    undecided = []
    for m,p,e,x in result['after_finite_bounds']:
        if x in exact:
            n = exact[x]
            lo,hi = (count_bounds(x) if x**4 <= 2169*10**22
                     else johnston_interval(x,independent))
            if not lo <= n <= hi:
                raise ArithmeticError(f'Count outside its interval at {x}')
            if gourdon and int(subprocess.check_output([gourdon,str(x**4),'--gourdon','--threads=1'])) != n:
                raise ArithmeticError(f'The direct count changed at {x}')
            if n == m*m:
                raise ArithmeticError(f'Exact witness at x={x}, m={m}')
        if x in parity:
            v = parity[x]
            if v not in (0,1) or (x in exact and exact[x]%2 != v):
                raise ArithmeticError(f'Invalid parity at {x}')
            if parity_binary and int(subprocess.check_output([parity_binary,str(x**4)])) != v:
                raise ArithmeticError(f'The parity changed at {x}')
        if x not in exact and parity.get(x,m%2) == m%2:
            undecided.append([m,p,e,x])
    if undecided != certificate['undecided']:
        raise ArithmeticError('The surviving root/input pairs disagree')
    noun = "pair" if len(undecided) == 1 else "pairs"
    print(f"{result['distinct_roots']:,} composite prime powers, {len(undecided)} unresolved {noun}")
    for m,p,e,x in undecided:
        print(f'm={p}^{e}={m}, x={x}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent', action='store_true')
    parser.add_argument('--gourdon', help='recompute all the recorded exact counts')
    parser.add_argument('--parity-binary', help='recompute all the recorded wide parities')
    args = parser.parse_args()
    verify(args.independent,args.gourdon,args.parity_binary)
