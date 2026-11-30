"""Exclude rational values of x^2/m for a square prime count at x^4."""

import argparse
import csv
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

from flint import arb, ctx

from audit import enclosure
from prime_count_bits import prime_sieve
from screen import count_bounds


BASE = Path(__file__).resolve().parent
PREFIX = 22_002
MAX_NUMERATOR = 512


def admissible_step(a):
    """Least positive s such that a divides u^2 exactly when s divides u."""
    step = 1
    rest = a
    p = 2
    while p*p <= rest:
        exponent = 0
        while rest % p == 0:
            rest //= p
            exponent += 1
        step *= p**((exponent+1)//2)
        p += 1
    return step*rest


def monotonicity_checks():
    """Check the small inputs and the numerical premises of the analytic bounds."""
    t = arb(10)
    if not t.ei() > t.exp()*(1/t+1/t**2):
        raise ArithmeticError('Could not establish the derivative bound for li(t)/t')
    if not (5*t*t.ei() < 6*t.exp() and 5*t**3 > 384*arb.pi()**2):
        raise ArithmeticError('The Schoenfeld square-root width bound failed')
    for x, m in zip(range(8, 13), (24, 29, 35, 42, 49)):
        fourth = arb(x**4)
        main = fourth.li()
        error = fourth.sqrt()*fourth.log()/(8*arb.pi())
        if not (main-error < m*m and m*m < main+error):
            raise ArithmeticError(f'The Schoenfeld interval lost its square at {x}')
    if not (4*arb(257).log())**3*257 < 16*arb.pi()*256**2:
        raise ArithmeticError('The analytic monotonicity threshold failed')
    if not 5*(4*arb(257).log())**2 < 8*arb.pi()*256:
        raise ArithmeticError('The cubic normalization threshold failed')
    first = 22_030
    lower, _ = count_bounds(first)
    if not (lower == enclosure(first)[0] and lower > 565*first**3 and lower > (3528*first)**2):
        raise ArithmeticError('The lower bound for the growth of a square root failed')
    x = PREFIX+1
    if not 64*(x+1)*arb(x+1).log()**3 < arb.pi()*x*x:
        raise ArithmeticError('The smooth crossing is not isolated to within 1/32')

    flags = prime_sieve(8**4)
    exact = [sum(flags[:x**4+1]) for x in range(2, 9)]
    if any(n*(x+1)**4 <= m*x**4 for x, n, m in zip(range(2, 8), exact, exact[1:])):
        raise ArithmeticError('Prime density failed to decrease at a small input')
    if any(n*(x+1)**3 >= m*x**3 for x, n, m in zip(range(2, 8), exact, exact[1:])):
        raise ArithmeticError('The cubic ratio failed to increase at a small input')
    prev, prev_high = count_bounds(8)
    for x in range(8, 256):
        low, high = count_bounds(x+1)
        if prev*(x+1)**4 <= high*x**4:
            raise ArithmeticError(f'The finite intervals overlap in prime density at {x}')
        if prev_high*(x+1)**3 >= low*x**3:
            raise ArithmeticError(f'The finite intervals overlap in cubic normalization at {x}')
        prev, prev_high = low, high

    with (BASE/'prefix.csv').open(newline='') as stream:
        counts = {int(row['x']): int(row['pi(x^4)']) for row in csv.DictReader(stream)}
    if list(exact) != [counts[x] for x in range(2, 9)] or any(
            counts[x]*(x+1)**4 <= counts[x+1]*x**4 or counts[x]*(x+1)**3 >= counts[x+1]*x**3
            for x in range(2, 256)):
        raise ArithmeticError('The exact-count cross-check failed')


def propose_lower(a, b, step, independent):
    """Propose consecutive multiples. Only the subsequent sign tests establish the result."""
    k = arb(a*a)/(b*b)
    initial_log = k+1+1/k
    target = 1/k
    if independent:
        y = (initial_log/4).exp().mid()
        for _ in range(ctx.prec.bit_length()+3):
            fourth = y**4
            density = fourth.li()/fourth
            derivative = 4*(1/fourth.log()-density)/y
            following = (y-(density-target)/derivative).mid()
            if following == y:
                break
            y = following
    else:
        v = initial_log
        for _ in range(ctx.prec.bit_length()+3):
            density = v.ei()/v.exp()
            following = (v-(density-target)/(1/v-density)).mid()
            if following == v:
                break
            v = following
        y = (v/4).exp()
    return int((y/step).mid().floor().unique_fmpz())*step


def side(a, b, x, independent):
    """Certify the sign of a^2*pi(x^4)/x^4-b^2. A zero return means unresolved."""
    if x < 8:
        raise ValueError('Schoenfeld requires x^4 >= 2657')
    fourth = arb(x**4)
    if independent:
        value = fourth.li()/fourth
        error = fourth.log()/(8*arb.pi()*fourth.sqrt())
    else:
        v = 4*arb(x).log()
        value = v.ei()/v.exp()
        error = v/(8*arb.pi()*x**2)
    if a*a*(value-error) > b*b:
        return 1
    if a*a*(value+error) < b*b:
        return -1
    return 0


def scan(limit, independent=False):
    if not 1 <= limit <= MAX_NUMERATOR:
        raise ValueError(f'Choose a positive numerator at most {MAX_NUMERATOR}')
    ctx.prec = 256 if independent else 192
    monotonicity_checks()
    low, upper = count_bounds(PREFIX)
    if (low, upper) != enclosure(PREFIX) or not 36*upper < PREFIX**4:
        raise ArithmeticError('The previously covered low-ratio range changed')
    digest = sha256()
    brackets = exceptional = 0
    widest = 0
    undecided = []
    for a in range(1, limit+1):
        step = admissible_step(a)
        for b in range(1, a//6+1):
            if gcd(a, b) != 1 or a*a*upper <= b*b*PREFIX**4:
                continue
            ctx.prec = 37*a*a//(100*b*b)+(180 if independent else 100)
            x = propose_lower(a, b, step, independent)
            signs = [side(a, b, x, independent), side(a, b, x+step, independent)]
            if signs == [1, -1]:
                brackets += 1
            else:
                if (signs[0] < 0 or signs[1] > 0 or side(a, b, x-step, independent) != 1
                        or side(a, b, x+2*step, independent) != -1):
                    raise ArithmeticError(f'Cannot certify an adjacent bracket at {a}/{b}')
                exceptional += 1
                undecided.extend([a,b,t] for t,sign in zip((x,x+step),signs) if sign == 0)
            raw = x.to_bytes((x.bit_length()+7)//8, 'big')
            digest.update(a.to_bytes(4, 'big')+b.to_bytes(4, 'big')+len(raw).to_bytes(4, 'big')+raw)
            widest = max(widest, x.bit_length())
    return {'numerator_limit': limit, 'strict_brackets': brackets, 'expanded_brackets': exceptional,
            'undecided': undecided, 'largest_lower_endpoint_bits': widest, 'bracket_sha256': digest.hexdigest()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent', action='store_true', help='locate in x and check li(x^4) at higher precision')
    parser.add_argument('--limit', type=int, default=MAX_NUMERATOR)
    args = parser.parse_args()
    result = scan(args.limit, args.independent)
    if args.limit == MAX_NUMERATOR and result != json.loads((BASE/'prime-ratio-certificate.json').read_text()):
        raise ArithmeticError('The published rational comparisons did not reproduce')
    print(json.dumps(result, indent=2))
