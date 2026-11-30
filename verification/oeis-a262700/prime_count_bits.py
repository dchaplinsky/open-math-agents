"""Verify the low-bit square tests and the prime-witness polynomial on a finite sample."""

from collections import Counter
from itertools import islice
from math import factorial, isqrt, prod


# The 224-bit enclosure in zero-screen.md, in the logarithmic-window calculation.
LOWER = 109_778_913_489_828_302_543_747_043_369_093_853_212
UPPER = 109_778_913_489_828_303_110_573_353_482_359_918_563


def polynomial_for_bits(bits):
    """Coefficients of the normalized one-or-even filter in increasing order."""
    if bits < 1:
        raise ValueError('The modulus requires a positive number of bits')
    modulus = 1 << bits
    degree = next(d for d in range(1, bits + 1) if (2**d * factorial(d)) % modulus == 0)
    coefficients = [1]
    for j in range(degree):
        expanded = [0] * (len(coefficients) + 1)
        for i, c in enumerate(coefficients):
            expanded[i] += 2*j*c
            expanded[i+1] += c
        coefficients = expanded
    at_one = prod(1 + 2*j for j in range(degree))
    inverse = pow(at_one, -1, modulus)
    return [c*inverse % modulus for c in coefficients]


def check_large_interval():
    candidates = range(isqrt(LOWER-1) + 1, isqrt(UPPER) + 1)
    squares = {m*m for m in candidates}
    if len(squares) != 27:
        raise ValueError('The root interval has changed')

    def residues(bits):
        return Counter(s % (1 << bits) for s in squares)

    residues8 = residues(8)
    if set(residues8) != {i*i for i in range(16)} or max(residues8.values()) != 2:
        raise ValueError('Unexpected residues modulo 256')
    if len(residues(14)) != 26 or len(residues(15)) != 27:
        raise ValueError('Unexpected minimum power of two for separating roots')
    if UPPER - LOWER >= 2**69:
        raise ValueError('69 bits do not specify every integer in this interval')
    first_square = min(squares)
    other = first_square + 2**68
    if not LOWER <= other <= UPPER or isqrt(other)**2 == other:
        raise ValueError('Missing the 68-bit ambiguity witness')
    for bits, degree in ((8, 5), (15, 8), (69, 36)):
        if len(polynomial_for_bits(bits))-1 != degree:
            raise ValueError(f'Unexpected filter degree for {bits} bits')
    return candidates, sorted(residues8), other


def prime_sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            start = p*p
            flags[start::p] = bytes((limit-start)//p + 1)
    return flags


def witness_sizes(limit):
    """Strict factor pairs times the number of square-divisor chains at each positive n."""
    strict_pairs = [0] * (limit + 1)
    for a in range(1, isqrt(limit)+1):
        for n in range(a*(a+1), limit+1, a):
            strict_pairs[n] += 1
    depth = 0
    while 2**(2**depth) <= limit:
        depth += 1
    chains = [1] * (limit + 1)
    for _ in range(depth):
        following = [1] * (limit + 1)  # The d=1 summand.
        for d in range(2, isqrt(limit)+1):
            weight = chains[d]
            for n in range(d*d, limit+1, d*d):
                following[n] += weight
        chains = following
    return [a*b for a, b in zip(strict_pairs, chains)]


def check_against_sieve(max_x=32):
    limit = max_x**4
    primes = prime_sieve(limit)
    sizes = witness_sizes(limit)
    for n in range(1, limit+1):
        if sizes[n] % 2 != primes[n] or (primes[n] and sizes[n] != 1):
            raise ValueError(f'Prime witness mismatch for {n}')
    filters = {k: polynomial_for_bits(k) for k in (1, 2, 4, 8, 15, 69)}
    max_degree = max(map(len, filters.values())) - 1
    counts = Counter()
    previous = 0
    for x in range(2, max_x+1):
        n = x**4
        counts.update(sizes[previous+1:n+1])
        previous = n
        moments = [sum(freq * w**i for w, freq in counts.items()) for i in range(max_degree+1)]
        expected = sum(islice(primes, 1, n+1))
        for bits, coefficients in filters.items():
            residue = sum(c*s for c, s in zip(coefficients, moments)) % (1 << bits)
            if residue != expected % (1 << bits):
                raise ValueError(f'Prime count differs at x={x} modulo 2^{bits}')
    return limit, sum(primes)


if __name__ == '__main__':
    roots, classes, ambiguity = check_large_interval()
    print(f'{len(roots)} candidate roots, {roots[0]} through {roots[-1]}')
    print('Allowed residues modulo 256:', classes)
    print('Square and nonsquare equal modulo 2^68:', roots[0]**2, ambiguity)
    limit, count = check_against_sieve()
    print(f'Checked every witness fiber through {limit} and the fourth-power counts; pi({limit})={count}')
