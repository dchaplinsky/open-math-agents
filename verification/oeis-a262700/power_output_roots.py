"""Exclude prescribed output roots m by bracketing m² at adjacent fourth powers."""

import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from flint import arb, ctx, fmpz


BASE = Path(__file__).resolve().parent
ROOT_CUTOFF = 77_739_924


def roots_to_check():
    roots = {base**exponent for base in range(2,513) for exponent in range(2,513)}
    roots.update(base**exponent for base in (2,10) for exponent in range(1,10_001))
    return sorted(roots)


def lower_input(target, independent):
    """Propose the integer just below the crossing of li(x^4) and the target count."""
    logarithm = target.log()
    v = logarithm + (logarithm + logarithm.log() - 1).log()
    if independent:
        x = (v/4).exp().mid()
        for _ in range(ctx.prec.bit_length()+2):
            fourth = x**4
            following = (x - (fourth.li()-target)*x.log()/x**3).mid()
            if following == x:
                break
            x = following
    else:
        for _ in range(ctx.prec.bit_length()+2):
            following = (v - (v.ei()-target)*v/v.exp()).mid()
            if following == v:
                break
            v = following
        x = (v/4).exp()
    return int(x.mid().floor().unique_fmpz())


def count_interval(x, independent):
    """Schoenfeld's two bounds at x^4, evaluated at the current Arb precision."""
    if x < 8:
        raise ValueError('The Schoenfeld interval requires x^4 >= 2657')
    if independent:
        fourth = arb(x**4)
        main = fourth.li()
        error = fourth.sqrt()*fourth.log()/(8*arb.pi())
    else:
        v = 4*arb(x).log()
        main = v.ei()
        error = x*x*v/(8*arb.pi())
    return main-error, main+error


def scan(independent):
    roots = roots_to_check()
    prefix = 0
    digest = sha256()
    for m in roots:
        if m <= ROOT_CUTOFF:
            prefix += 1
            continue
        ctx.prec = m.bit_length()//2 + (165 if independent else 100)
        square = m*m
        proposed = lower_input(arb(square), independent)
        _, before = count_interval(proposed, independent)
        after, _ = count_interval(proposed+1, independent)
        if not (before < square and square < after):
            raise ArithmeticError(f'The candidate was not excluded for a {m.bit_length()}-bit root')
        for value in (m, proposed):
            raw = value.to_bytes((value.bit_length()+7)//8, 'big')
            digest.update(len(raw).to_bytes(4, 'big')+raw)
    return {'distinct_roots':len(roots), 'from_prefix':prefix,
            'strict_brackets':len(roots)-prefix, 'bracket_sha256':digest.hexdigest()}


def check_indexed_primes(path):
    """Verify decimal roots through 10^12 against the published p_(10^j) table."""
    table = dict(tuple(map(int,line.split())) for line in path.read_text().splitlines()
                 if line.strip() and not line.startswith('#'))
    for k in range(1,13):
        p = table[2*k]
        x = isqrt(isqrt(p))
        following = p+1
        while not fmpz(following).is_prime():
            following += 1
        if not (fmpz(p).is_prime() and x**4 < p < following < (x+1)**4):
            raise ArithmeticError(f'The indexed-prime gap check failed for 10^{k}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent', action='store_true',
                        help='use Newton iteration in x, li(x^4) and increased precision')
    parser.add_argument('--indexed-prime-table', type=Path, help='cross-check a local OEIS b006988.txt')
    args = parser.parse_args()
    if args.indexed_prime_table:
        check_indexed_primes(args.indexed_prime_table)
    result = scan(args.independent)
    if result != json.loads((BASE/'power-output-certificate.json').read_text()):
        raise ArithmeticError('The archived list of exclusions changed')
    print(json.dumps(result, indent=2))
