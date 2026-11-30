"""Enumerate bounded solutions of pi(x^4) pi(y^4) = z^4, using rigorous prime-count intervals."""
import argparse
from bisect import bisect_left, bisect_right
import csv
from hashlib import sha256
import itertools
import json
from math import isqrt, prod
from pathlib import Path

from flint import arb, ctx, fmpz


PREFIX_SHA256 = '1c9dc8260292208236a4ffda1a3ca74184b9baa3e7d4a33adfa7035e60d3a108'


def read_prefix(path):
    if sha256(path.read_bytes()).hexdigest() != PREFIX_SHA256:
        raise ValueError('The exact prime-count table does not match the verified prefix.')
    with path.open(newline='') as f:
        rows = list(csv.DictReader(f))
    counts = []
    for x, row in enumerate(rows, 2):
        value = int(row['pi(x^4)'])
        assert int(row['x']) == x and int(row['x^4']) == x**4
        assert int(row['floor(sqrt(pi(x^4)))']) == isqrt(value)
        counts.append(value)
    assert len(counts) == 2340 and counts[0] == 6 and counts[-1] == 1_001_200_523_719
    assert all(first < second for first, second in zip(counts, counts[1:]))
    return counts


def partner_targets(counts, limit):
    """Return (required partner count, fourth root, smaller input) triples."""
    if limit**2 >= counts[-1]:
        raise ValueError('The prefix must pass the square of the proposed product-root limit.')
    targets = []
    for x, u in enumerate(counts, 2):
        if u > limit**2:
            break
        factors = fmpz(u).factor()
        assert all(p.is_prime() and e >= 1 for p, e in factors)
        assert len({int(p) for p, _ in factors}) == len(factors)
        assert prod(int(p)**e for p, e in factors) == u
        b = prod(int(p)**((e + 3)//4) for p, e in factors)
        # z >= ceil(sqrt(u)) is equivalent to u <= v when u*v = z^4.
        first_root = isqrt(u - 1) + 1
        for t in range((first_root + b - 1)//b, limit//b + 1):
            z = b*t
            v, remainder = divmod(z**4, u)
            assert remainder == 0 and u <= v
            targets.append((v, z, x))
    return sorted(targets)


def count_bounds(y):
    """Inclusive integer enclosure of pi(y^4), used for y beyond the exact prefix."""
    n = y**4
    if not 2657 <= n <= 2169*10**22:
        raise ValueError(f'{n} falls outside the implemented prime-count bound')
    a = arb(n)
    ell = a.log()
    li = a.li()
    if n <= 10**19:
        # Büthe, Theorem 2, inequalities (1.9) and (1.10).
        error = (arb(y*y)/ell) * (arb(195)/100 + arb(39)/(10*ell) + arb(195)/(10*ell**2))
        lo, hi = li - error - 2, li + 2
    else:
        # Johnston, Proposition 3.1. A two-unit margin also covers the offset-li convention.
        error = arb(y*y)*ell/(8*arb.pi())
        lo, hi = li - error - 2, li + error + 2
    return int(lo.lower().ceil().unique_fmpz()), int(hi.upper().floor().unique_fmpz())


def screen(counts, product_limit, square_limit):
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled for the numerical checks.')
    if square_limit < 1:
        raise ValueError('The square-root limit must be positive.')
    targets = partner_targets(counts, product_limit)
    values = [v for v, _, _ in targets]
    if not values:
        raise ValueError('Use a product-root limit of at least 6.')
    exact = {v: x for x, v in enumerate(counts, 2)}
    prefix_matches = [(z, x, exact[v], v) for v, z, x in targets if v in exact]
    prefix_squares = [(x, isqrt(v)) for x, v in enumerate(counts, 2)
                      if isqrt(v)**2 == v and v <= square_limit**2]
    product_cases = []
    square_cases = []
    bound = max(values[-1], square_limit**2)
    for y in itertools.count(len(counts) + 2):
        lo, hi = count_bounds(y)
        if lo > bound:
            break  # pi is monotone, regardless of the monotonicity of the enclosure.
        if lo <= square_limit**2:
            first = isqrt(lo - 1) + 1
            last = min(isqrt(hi), square_limit)
            square_cases.extend((y, m) for m in range(first, last + 1))
        left, right = bisect_left(values, lo), bisect_right(values, hi)
        product_cases.extend((z, x, y, v) for v, z, x in targets[left:right])
    return dict(product_limit=product_limit, square_limit=square_limit,
                prefix_inputs=len(counts), target_count=len(targets),
                distinct_targets=len(set(values)), targets_within_prefix=bisect_right(values,counts[-1]),
                max_target=values[-1], first_excluded_input=y, lower_at_stop=lo,
                prefix_products=prefix_matches, prefix_squares=prefix_squares,
                product_cases=sorted(product_cases), square_cases=square_cases)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prefix', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--product-limit', type=int, default=1_000_000)
    p.add_argument('--square-limit', type=int, default=10_000_000)
    p.add_argument('--bits', type=int, default=128)
    args = p.parse_args()
    ctx.prec = args.bits
    result = screen(read_prefix(args.prefix), args.product_limit, args.square_limit)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print({k:len(v) if isinstance(v,list) else v for k,v in result.items()}, flush=True)


if __name__ == '__main__':
    main()
