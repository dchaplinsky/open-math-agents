"""Reproduce the candidate list by looking up each target in a table of disjoint intervals."""
import argparse
from bisect import bisect_left
from collections import Counter
import csv
import itertools
import json
from math import isqrt, prod
from pathlib import Path
import subprocess

from flint import arb, ctx, fmpq


def enclosure(y):
    n = y**4
    if not 2657 <= n <= 21_690_000_000_000_000_000_000_000:
        raise ValueError(f'No analytic enclosure is available for {n}')
    log_n = arb(n).log()
    li_n = log_n.ei()
    if n <= 10**19:
        # The three coefficients in Büthe (1.9) as exact rational numbers.
        a, b, c = fmpq(39, 20), fmpq(39, 10), fmpq(39, 2)
        error = arb(y**2) * (a + (b + c / log_n) / log_n) / log_n
        lower, upper = li_n - error, li_n
    else:
        error = arb(n).sqrt() * log_n / (arb.pi() * 8)
        lower, upper = li_n - error, li_n + error
    return (int(lower.lower().ceil().unique_fmpz()) - 2,
            int(upper.upper().floor().unique_fmpz()) + 2)


def read_exact(path):
    with path.open(newline='') as source:
        rows = list(csv.DictReader(source))
    values = [0, 0]
    for row in rows:
        y = len(values)
        value = int(row['pi(x^4)'])
        assert int(row['x']) == y and int(row['x^4']) == y**4
        assert int(row['floor(sqrt(pi(x^4)))']) == isqrt(value)
        assert value > values[-1]
        if y**4 >= 2657:
            lo, hi = enclosure(y)
            assert lo <= value <= hi
        values.append(value)
    return values


def read_factors(values):
    text = subprocess.check_output(['factor', *map(str, values)], text=True)
    factors = {}
    for line in text.splitlines():
        value, factors_text = line.split(':')
        primes = list(map(int, factors_text.split()))
        assert prod(primes) == int(value)
        factors[int(value)] = Counter(primes)
    assert set(factors) == set(values)
    return factors


def check_ledger(path, square_cases, lower, upper):
    with path.open(newline='') as source:
        rows = list(csv.DictReader(source))
    assert len(rows) == len({int(row['y']) for row in rows})
    actual = {}
    for row in rows:
        y = int(row['y'])
        value = int(row['gourdon'])
        assert value == int(row['deleglise_rivat'])
        assert lower[y] <= value <= upper[y]
        actual[y] = value
    assert set(actual) == {y for y, _ in square_cases}
    return [(y, m) for y, m in square_cases if actual[y] == m*m]


def audit(prefix, plan, ledger=None, first=None):
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled for the numerical checks.')
    ctx.prec = 192
    exact = read_exact(prefix)
    z_max, m_max = plan['product_limit'], plan['square_limit']
    assert exact[2] == 6 and exact[-1] > z_max**2
    lower, upper = exact.copy(), exact.copy()
    # This bound follows immediately from u >= 6, independently of the enumerated targets.
    max_value = max(z_max**4 // 6, m_max**2)
    while lower[-1] <= max_value:
        lo, hi = enclosure(len(lower))
        assert upper[-1] < lo <= hi
        lower.append(lo)
        upper.append(hi)

    square_cases = []
    for y in range(2, len(lower)):
        if lower[y] > m_max**2:
            break
        m = isqrt(lower[y] - 1) + 1
        while m <= m_max and m*m <= upper[y]:
            square_cases.append([y, m])
            m += 1
    expected_squares = sorted(plan['square_cases'] + plan['prefix_squares'])
    assert square_cases == expected_squares

    inputs = [u for u in exact[2:] if u <= z_max**2]
    factors = read_factors(inputs)
    cases = []
    targets = set()
    n_targets = n_within = 0
    for x, u in enumerate(inputs, 2):
        complement = prod(p**((-e) % 4) for p, e in factors[u].items())
        divisor = isqrt(isqrt(complement * u))
        assert divisor**4 == complement * u
        for t in itertools.count(1):
            z = t * divisor
            if z > z_max:
                break
            v = complement * t**4
            if v < u:
                continue
            assert u * v == z**4
            n_targets += 1
            n_within += v <= exact[-1]
            targets.add(v)
            y = bisect_left(upper, v, lo=2)
            if lower[y] <= v:
                cases.append([z, x, y, v])
    cases.sort()
    assert cases == sorted(plan['product_cases'] + plan['prefix_products'])
    assert (n_targets, len(targets), n_within, max(targets)) == (
        plan['target_count'], plan['distinct_targets'], plan['targets_within_prefix'], plan['max_target'])
    stop = plan['first_excluded_input']
    assert lower[stop] == plan['lower_at_stop']
    assert lower[stop - 1] <= max(max(targets), m_max**2) < lower[stop]
    print(f'{n_targets:,} partner counts; {len(cases)} product candidates; '
          f'{len(square_cases)} square candidates. Exact prefix and intervals agree.')
    if ledger:
        hits = check_ledger(ledger, square_cases, lower, upper)
        print('Exact square matches:', hits)
        assert not hits
    if first:
        row = json.loads(first.read_text())
        z, x, y, v = cases[0]
        assert [row[k] for k in ('z', 'x', 'y', 'target')] == [z, x, y, v]
        assert row['n'] == y**4 and exact[x] * v == z**4
        value = row['gourdon']
        assert lower[y] <= value <= upper[y] and value != v
        assert row['deleglise_rivat'] == value
        print(f'First product candidate excluded; {len(cases) - 1} left; next z = {cases[1][0]:,}.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prefix', type=Path, required=True)
    p.add_argument('--screen', type=Path, required=True)
    p.add_argument('--ledger', type=Path)
    p.add_argument('--first', type=Path)
    args = p.parse_args()
    audit(args.prefix, json.loads(args.screen.read_text()), args.ledger, args.first)
