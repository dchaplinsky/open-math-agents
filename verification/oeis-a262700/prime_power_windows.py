"""Reproduce the weighted prime-power and Chebyshev bounds at fourth powers."""
import argparse
from array import array
from bisect import bisect_right
import csv
from functools import lru_cache
from hashlib import sha256
from math import isqrt, lcm
from pathlib import Path

from flint import arb, ctx, fmpz

from audit import enclosure
from prime_count_bits import prime_sieve
from prime_power_bits import integer_root
from screen import count_bounds

FIRST, LAST = 22_030, 56_234
# Büthe's Tables 1 and 2, rows starting at 10^16 times successive powers of two.
CHEBYSHEV = ((-88, 74), (-87, 70), (-65, 73), (-82, 77), (-71, 92),
             (-78, 71), (-94, 82), (-94, 75), (-82, 86), (-83, 94))
WEIGHTED = ((-94, 80), (-93, 76), (-71, 79), (-88, 83), (-77, 98),
            (-84, 77), (-100, 88), (-100, 80), (-87, 91), (-88, 99))
DENOMINATOR = lcm(*range(1, (LAST**4).bit_length()+1))
BASE = Path(__file__).resolve().parent


def zero_count(t):
    n = arb(t).zeta_nzeros().unique_fmpz()
    if n is None:
        raise ArithmeticError(f'The zero count at {t} was not certified')
    return int(n)


def verify_primitive():
    # Sum an upper bound on 1/gamma^2 over both signs of the ordinates.
    start, stop = 14, 2048
    count = zero_count(start)
    assert count == 0
    low_sum = arb(0)
    while start < stop:
        end = min(stop, start + max(1, start // 100))
        next_count = zero_count(end)
        assert next_count >= count
        low_sum += 2 * arb(next_count-count) / start**2
        start, count = end, next_count
    total = low_sum + 2 * (arb(stop).log()+1) / (arb.pi()*stop)
    assert count == 1561 and total < arb(1)/20

    anchor = arb(10**6)
    height = arb(3 * 10**12)
    k = (height.log()+1) / (arb.pi()*height)
    budget = arb(1)/20 + k*arb(10**19).sqrt() + (2+k)/anchor.sqrt() + 1/(anchor*anchor.sqrt())
    assert budget < arb(1)/15
    assert arb(194)/100 * anchor.sqrt()/anchor.log() + 2 < 144
    assert anchor.sqrt()/(15*anchor.log()**2) < 1 and anchor.log() > 13
    assert (1+2/anchor.log())/(arb(1)/2-2/anchor.log()) < arb(10)/3


def segmented_counts(first, last):
    """Count primes at every x^2 by sieving odd integers in consecutive segments."""
    limit = last**2
    base = [p for p, prime in enumerate(prime_sieve(last)) if prime and p > 2]
    thresholds = iter((x*x, x) for x in range(first, last+1))
    mark = next(thresholds, None)
    counts = {}
    total = 1  # The only even prime.
    size_limit = 1 << 19
    for left in range(3, limit+1, 2*size_limit):
        right = min(limit, left+2*(size_limit-1))
        size = (right-left)//2+1
        flags = bytearray([1])*size
        for p in base:
            if p*p > right:
                break
            multiple = max(p*p, ((left+p-1)//p)*p)
            if multiple % 2 == 0:
                multiple += p
            index = (multiple-left)//2
            if index < size:
                flags[index::p] = bytes((size-1-index)//p+1)
        prev = 0
        while mark and mark[0] <= left+2*size-1:
            stop = min(size, (mark[0]-left)//2+1)
            total += flags.count(1, prev, stop)
            counts[mark[1]] = total
            prev = stop
            mark = next(thresholds, None)
        total += flags.count(1, prev)
    assert mark is None and len(counts) == last-first+1
    return counts


def make_small_pi():
    limit = integer_root(LAST**4, 3)
    primes = array('I', (p for p, prime in enumerate(prime_sieve(limit)) if prime))
    return lru_cache(maxsize=None)(lambda k: bisect_right(primes, k))


def prime_count_library(path):
    import ctypes
    library = ctypes.CDLL(str(path.resolve()))
    library.primecount_set_num_threads(1)
    count = library.primecount_pi
    count.argtypes = [ctypes.c_int64]
    count.restype = ctypes.c_int64
    return lambda x: count(x*x)


def integer_bounds(lo, hi):
    return int(lo.lower().ceil().unique_fmpz()), int(hi.upper().floor().unique_fmpz())


def enclosures(x, pi_square, pi_small, independent):
    n = x**4
    block = (n//10**16).bit_length()-1
    # The published dyadic tables start at 10^16. The original search starts later.
    assert 10_000 <= x <= LAST and 10**16 << block <= n <= min(10**19, 10**16 << (block+1))
    if independent:
        scaled = pi_square*(DENOMINATOR//2)
        for j in range(3, n.bit_length()):
            scaled += pi_small(integer_root(n, j))*(DENOMINATOR//j)
        correction = arb(scaled)/DENOMINATOR
        log_n = 4*arb(x).log()
        center = log_n.ei()-correction
    else:
        correction = arb(pi_square)/2
        n_z = fmpz(n)
        for j in range(3, n.bit_length()):
            correction += arb(pi_small(int(n_z.root(j))))/j
        log_n = arb(n).log()
        center = arb(n).li()-correction
    scale = arb(x*x)/(100*log_n)
    lower, upper = WEIGHTED[block]
    weighted = integer_bounds(center-upper*scale-2, center-lower*scale+2)
    lower, upper = CHEBYSHEV[block]
    error = 150+arb(x*x)/(3*log_n**2)
    chebyshev = integer_bounds(center-upper*scale-error, center-lower*scale+error)
    return weighted, chebyshev


def screen(library, bits):
    ctx.prec = bits
    verify_primitive()
    independent = library is None
    pi2 = (segmented_counts(FIRST, LAST).__getitem__ if independent else prime_count_library(library))
    pi_small = make_small_pi()
    remaining = []
    single, weighted = 0, 0
    squares_hash, interval_hash = sha256(), sha256()
    for x in range(FIRST, LAST+1):
        a, b = enclosure(x) if independent else count_bounds(x)
        m = isqrt(b)
        assert 0 <= m-isqrt(a-1) <= 1
        value = pi2(x)
        assert value > 0
        squares_hash.update(value.to_bytes(4, 'big'))
        if m*m < a:
            continue
        single += 1
        (wlo, whi), (clo, chi) = enclosures(x, value, pi_small, independent)
        lo, hi = max(a, wlo, clo), min(b, whi, chi)
        assert lo <= hi
        weighted += wlo <= m*m <= whi
        for number in (x, m, wlo, whi, clo, chi):
            interval_hash.update(number.to_bytes(8, 'big'))
        if lo <= m*m <= hi:
            remaining.append((x, m))
    print(f'{single} broad candidates, {weighted} after Table 2, {len(remaining)} after both tables')
    print('Square prime counts SHA-256', squares_hash.hexdigest())
    print('Candidate interval endpoints SHA-256', interval_hash.hexdigest())
    assert (single, weighted, len(remaining)) == (5406, 4727, 4485)
    assert squares_hash.hexdigest() == '02d3f6db07a0a1745c9db78164980fccb6789632a51eb3c0d99e26de15d2f724'
    assert interval_hash.hexdigest() == '0526587ec9423377d3c1b459a6eaabc8f99b8df4a7263ebb03623469d9ceb93c'
    return remaining


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library', type=Path, help='use libprimecount and FLINT integer roots')
    parser.add_argument('--bits', type=int, default=192)
    parser.add_argument('--output', type=Path, help='write the list of remaining candidates')
    opts = parser.parse_args()
    rows = screen(opts.library, opts.bits)
    if opts.output:
        with opts.output.open('w', newline='') as stream:
            writer = csv.writer(stream, lineterminator='\n')
            writer.writerow(('x', 'root'))
            writer.writerows(rows)
    else:
        with (BASE/'power-window-candidates.csv').open() as stream:
            expected = [(int(r['x']), int(r['root'])) for r in csv.DictReader(stream)]
        assert rows == expected


if __name__ == '__main__':
    main()
