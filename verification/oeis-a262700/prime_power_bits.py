"""Verify the prime-power correction at 10^40 and the polynomial in coprime factor pairs."""

import argparse
from collections import Counter
from functools import lru_cache
from math import comb, gcd, isqrt, prod
import subprocess

from prime_count_bits import LOWER, UPPER, prime_sieve


TARGET = 10**40
# A006880 for 10^20. The other three counts were computed with Gourdon 9.1
# and Deleglise–Rivat 7.10. Endpoints below five million are sieved on each run.
LARGE_COUNTS = {
    10**20: 2_220_819_602_560_918_840,
    21_544_346_900_318: 726_258_794_983,
    10**10: 455_052_511,
    10**8: 5_761_455,
}


def integer_root(n, exponent):
    lo, hi = 0, 1 << ((n.bit_length()+exponent-1)//exponent)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**exponent <= n:
            lo = mid
        else:
            hi = mid
    if not lo**exponent <= n < (lo+1)**exponent:
        raise ArithmeticError('Integer root failed its endpoint inequalities')
    return lo


def higher_prime_powers(gourdon=None, deleglise_rivat=None):
    small = prime_sieve(5_000_000)

    @lru_cache(maxsize=None)
    def primes_at(n):
        if n < len(small):
            return sum(small[:n+1])
        expected = LARGE_COUNTS[n]
        for binary, flag in ((gourdon, '--gourdon'), (deleglise_rivat, '--deleglise-rivat')):
            if binary and int(subprocess.check_output([binary, str(n), flag, '--threads=1'])) != expected:
                raise ValueError(f'{flag} disagrees at {n}')
        return expected

    return sum(primes_at(integer_root(TARGET, a)) for a in range(2, TARGET.bit_length()))


def power_filter(bits):
    """Coefficients of the filter for the weights 1, 2, 4, ... in increasing order."""
    if bits < 1:
        raise ValueError('The modulus requires a positive number of bits')
    d = 0
    while d*(d+1)//2 < bits:
        d += 1
    modulus = 1 << bits
    coefficients = [1]
    for j in range(1, d+1):
        expanded = [0] * (len(coefficients)+1)
        for i, c in enumerate(coefficients):
            expanded[i] -= 2**j*c
            expanded[i+1] += c
        coefficients = expanded
    inverse = pow(prod(1-2**j for j in range(1, d+1)), -1, modulus)
    return [c*inverse % modulus for c in coefficients]


def verify_weights(limit=100_000):
    flags = prime_sieve(limit)
    omega = bytearray(limit+1)
    prime_powers = bytearray(limit+1)
    for p in range(2, limit+1):
        if flags[p]:
            for n in range(p, limit+1, p):
                omega[n] += 1
            v = p
            while v <= limit:
                prime_powers[v] = 1
                v *= p
    pairs = [0] * (limit+1)
    for a in range(1, isqrt(limit)+1):
        for b in range(a+1, limit//a+1):
            if gcd(a, b) == 1:
                pairs[a*b] += 1
    if any(w != 2**(omega[n]-1) for n, w in enumerate(pairs[2:], 2)):
        raise ValueError('A coprime factor-pair weight disagrees with the distinct-prime count')
    frequencies = Counter(pairs[2:])
    order = max(omega)
    values = [sum(count * j**(w.bit_length()-1) for w, count in frequencies.items())
              for j in range(1, order+1)]
    recovered = sum((-1)**(j-1)*comb(order,j)*v for j, v in enumerate(values, 1))
    if recovered != sum(prime_powers):
        raise ValueError('Exact interpolation disagrees with the prime-power sieve')
    for bits, degree in ((1,1), (7,4), (8,4), (15,5), (69,12)):
        coeffs = power_filter(bits)
        if len(coeffs) != degree+1:
            raise ValueError('Unexpected filter degree')
        moments = [sum(count * w**i for w, count in frequencies.items()) for i in range(degree+1)]
        residue = sum(c*s for c, s in zip(coeffs, moments)) % (1 << bits)
        if residue != sum(prime_powers) % (1 << bits):
            raise ValueError(f'Prime-power moment sum differs modulo 2^{bits}')
    return sum(prime_powers), sum(flags)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gourdon', help='recompute the four large prime-count anchors')
    parser.add_argument('--deleglise-rivat', help='recompute the four anchors by the second method')
    args = parser.parse_args()
    correction = higher_prime_powers(args.gourdon, args.deleglise_rivat)
    primes = [p for p, flag in enumerate(prime_sieve(103)) if flag]
    if len(primes) != 27 or not prod(primes[:-1]) <= TARGET < prod(primes):
        raise ValueError('The sharp bound of 26 distinct prime factors has changed')
    possible = range(isqrt(LOWER-1)+1, isqrt(UPPER)+1)
    residues = sorted({(m*m+correction) % 256 for m in possible})
    print(f'Proper powers of primes through 10^40: {correction}, residue {correction%256} modulo 256')
    print('Allowed residues for the total number of prime powers modulo 256:', residues)
    print('Normalized coefficients modulo 256, constant first:', power_filter(8))
    print('Sample totals for prime powers and primes through 100000:', verify_weights())
