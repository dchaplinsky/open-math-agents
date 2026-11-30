"""Exclude quartic square hits whose input and root are powers of a common base."""
import argparse
from array import array
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path

from flint import arb, ctx

from prime_power_bits import integer_root
from screen import read_prefix

LIMIT = 1_000_000
BASE = Path(__file__).resolve().parent


def forward_powers(limit):
    extra = {}
    for a in range(2, isqrt(limit)+1):
        A, d = a*a, 2
        while A <= limit:
            extra.setdefault(A, []).append((a, d))
            A, d = A*a, d+1
    for A in range(2, limit+1):
        yield A, sorted([(A, 1), *extra.get(A, [])])


def factored_powers(limit):
    smallest = array('I', range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if smallest[p] == p:
            for k in range(p*p, limit+1, p):
                if smallest[k] == k:
                    smallest[k] = p
    for A in range(2, limit+1):
        n, g = A, 0
        while n > 1:
            p, e = smallest[n], 0
            while n % p == 0:
                n //= p
                e += 1
            g = gcd(g, e)
        representations = [(A, 1)]
        for d in range(2, g+1):
            if g % d == 0:
                a = integer_root(A, d)
                assert a**d == A
                representations.append((a, d))
        yield A, sorted(representations)


def direct_window(t, a):
    log_power = 4*arb(a).log()
    r = int(((t+1)/log_power).floor().unique_fmpz())+1
    L = r*log_power
    assert log_power > 1 and L > t+1
    if L >= t+2:
        return []
    if not L >= 12*arb(10).log():
        assert L < 12*arb(10).log()
        return []
    center = L-1-1/L
    low, high = center-arb(369)/(100*L**2), center-arb(285)/(100*L**2)
    if low >= t or high <= t:
        return []
    return [r]


def rational_window(t, a):
    # Use exact integer comparisons after a directed fixed-point bound on log(a).
    scale = 1 << 144
    ell = int((arb(a).log()*scale).floor().unique_fmpz())
    v, w = t+1, t+2
    low_num, low_den = 100*v*w*w+100*w+285, 100*w*w
    high_num, high_den = 100*v*v*v+100*v+369, 100*v*v
    first = (scale*low_num)//(4*(ell+1)*low_den)+1
    last = (scale*high_num-1)//(4*ell*high_den)
    assert last <= first
    if first > last:
        return []
    # Only materialize a power after proving its exponent is small or the base is small.
    if first <= 10 and a**first < 1000:
        return []
    return [first]


def verify(independent):
    ctx.prec = 256 if independent else 128
    tests = factored_powers(LIMIT) if independent else forward_powers(LIMIT)
    window = rational_window if independent else direct_window
    # The Axler inequalities are used at N >= 10^12. Below this use exact small counts.
    prefix = read_prefix(BASE/'prefix.csv')
    assert len(prefix) >= 998 and all(isqrt(n)**2 < n for n in prefix[:998])
    digest = sha256()
    checked = 0
    survivors = []
    for A, representations in tests:
        t = A*A
        for a, d in representations:
            assert a**d == A
            digest.update(A.to_bytes(4, 'big')+a.to_bytes(4, 'big')+d.to_bytes(1, 'big'))
            checked += 1
            survivors.extend((A, a, d, r) for r in window(t, a))
    print(checked, 'common-base representations;', len(survivors), 'remaining;', digest.hexdigest())
    assert checked == 1_001_176
    assert digest.hexdigest() == '82396fed60f30e8ad5db248256a5e7c92436d674e6f3fa98d3942f5b5e243201'
    if survivors:
        print(survivors[:50])
        raise ArithmeticError('A possible common-base prime count needs a separate check')
    z = arb(LIMIT)
    assert z**2/(4*z.log()) > 18_000_000_000


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent', action='store_true')
    verify(parser.parse_args().independent)
