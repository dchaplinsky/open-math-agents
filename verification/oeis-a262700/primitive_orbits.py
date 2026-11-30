"""Verify primitive-tuple congruences, including the three-factor test at ten billion."""
import argparse
from bisect import bisect_right
from functools import lru_cache
import json
from math import comb, gcd, prod
from pathlib import Path
import subprocess

from prime_count_bits import prime_sieve
from prime_power_bits import LARGE_COUNTS, integer_root

BASE = Path(__file__).resolve().parent
MODULI = (3, 5, 7, 11, 29, 79)


def local_coefficient(q, exponent):
    """Count weak q-part compositions of the exponent with some part zero."""
    positive = comb(exponent - 1, q - 1) if exponent >= q else 0
    return comb(exponent + q - 1, q - 1) - positive


def check_small(limit=12_000):
    primes = [p for p, flag in enumerate(prime_sieve(limit)) if flag]
    factors = [[] for _ in range(limit + 1)]
    powers = {}
    for p in primes:
        for n in range(p, limit + 1, p):
            v, exponent = n, 0
            while v % p == 0:
                v //= p
                exponent += 1
            factors[n].append(exponent)
        v, exponent = p, 1
        while v <= limit:
            powers[v] = exponent
            v *= p
            exponent += 1

    actual = [0] * (limit + 1)
    for a in range(1, limit + 1):
        for b in range(1, limit // a + 1):
            common = gcd(a, b)
            for c in range(1, limit // (a * b) + 1):
                if gcd(common, c) == 1:
                    actual[a*b*c] += 1

    for n in range(1, limit + 1):
        assert actual[n] == prod(3*e for e in factors[n])
    for q in MODULI:
        weights = [0] + [local_coefficient(q, e) for e in range(1, 134)]
        for e, value in enumerate(weights[1:], start=1):
            assert value % q == 0
            assert value // q % q == (pow(e, -1, q) if e % q else 0)
        total = 1
        correction = 0
        for n in range(2, limit + 1):
            total += prod(weights[e] for e in factors[n])
            e = powers.get(n, 0)
            if e > 1 and e % q:
                correction += pow(e, -1, q)
            assert (total - 1) % q == 0
            assert ((total-1)//q - correction) % q == bisect_right(primes, n) % q


def target_results(directory):
    small = [p for p, flag in enumerate(prime_sieve(5_000_000)) if flag]
    higher = json.loads((directory/'slope-zero-certificate.json').read_text())['small_prime_counts']
    counts = {int(n): v for n, v in higher.items()}
    for n, value in LARGE_COUNTS.items():
        assert counts.setdefault(n, value) == value

    @lru_cache(maxsize=None)
    def pi(n):
        if n <= 5_000_000:
            v = bisect_right(small, n)
            assert counts.get(n, v) == v
            return v
        return counts[n]

    certificates = json.loads((directory/'psi-targets.json').read_text())
    out = {}
    for x in (629734, 2503191, 10**10):
        n = x**4
        powers = []
        for e in range(2, n.bit_length()):
            r = integer_root(n, e)
            assert r**e <= n < (r+1)**e
            powers.append((e, pi(r)))
        roots = sorted(map(int, certificates['224']['required_psi_times_100000000'][str(x)]))
        if x == 629734:
            roots = [m for m in roots if m % 2 == 0]
        correction = sum(e*v for e, v in powers)
        allowed = sorted({(1 + 3*(m*m + correction)) % 9 for m in roots})
        prime_square_root = {629734:234067**2, 2503191:907397**2}.get(x)
        row = dict(weighted_correction=correction, primitive_triples_mod_9=allowed)
        if prime_square_root is not None:
            row['prime_square_target_mod_9'] = (1 + 3*(prime_square_root**2 + correction)) % 9
        if x == 10**10:
            squares = [m*m for m in roots]
            assert len(squares) == 26 and correction == 4_441_641_385_749_644_216 and allowed == [1, 7]
            separates = lambda d: len({s % d for s in squares}) == len(squares)
            row['first_distinguishing_modulus'] = next(d for d in range(2, 256) if separates(d))
            row['first_distinguishing_prime'] = next(p for p in small if separates(p))
            moduli = [2, 6, 30, 210, 2310, 768]
            row['distinct_candidate_residues'] = {d: len({s % d for s in squares}) for d in moduli}
            row['odd_prime_corrections'] = {q:sum(pow(e,-1,q)*v for e,v in powers if e % q) % q for q in MODULI}
            assert row['first_distinguishing_modulus'] == 58 and row['first_distinguishing_prime'] == 79
            bounds = json.loads((directory/'triangular-window.json').read_text())['224']['result']['prime_count']
            lo, hi = map(int, bounds)
            odd_primes = [p for p in small if 3 <= p <= 59]
            product = prod(odd_primes)
            assert product // 59 <= hi-lo < product
            row['odd_moduli_for_exact_reconstruction'] = odd_primes
            row['modulus_product'] = product
        out[x] = row
    return out


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('The verifier requires Python assertions.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=BASE)
    parser.add_argument('--thirds', type=Path, help='recompute the modular examples with the separate C++ counter')
    args = parser.parse_args()
    check_small()
    print('Ordinary prime counts agree at every integer through 12000 for all six odd moduli.')
    if args.thirds:
        limit = 2_000_000
        primes = [p for p, flag in enumerate(prime_sieve(limit)) if flag]
        checks = {0, 1, 2, 9999, 10000, 10001, limit}
        for a in range(22, 126, 4):
            checks.update([a**3-1, a**3, a**3+1])
        for n in sorted(checks):
            residue = int(subprocess.check_output([args.thirds.resolve(), str(n)]))
            assert residue == bisect_right(primes, n) % 3
        print(f'C++ cube boundaries and sieve transitions checked at {len(checks)} inputs.')
        for x,m,n in ((1000,0,37607912018),(2536,1168016,1364261560349)):
            result = int(subprocess.check_output([args.thirds.resolve(),str(x**4)]))
            assert result == n % 3 == 2
            if m:
                assert m*m % 3 == 1
            print(f'x={x}, prime count is {result} modulo three')
    print(json.dumps(target_results(args.source), indent=2))
