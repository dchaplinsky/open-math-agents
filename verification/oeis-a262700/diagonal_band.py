"""Check every square root through 16,713,674 and every input through 10,000."""
import argparse
import csv
from itertools import count
from math import isqrt
from pathlib import Path
import subprocess

from flint import ctx

from audit import enclosure
from screen import count_bounds, read_prefix


BASE = Path(__file__).resolve().parent
OLD_LIMIT = 10_000_000
LIMIT = 16_713_674


def candidates(prefix, bounds, bits):
    ctx.prec = bits
    lower_band, upper_band = {}, {}
    for x in count(len(prefix) + 2):
        lo, hi = bounds(x)
        if lo > LIMIT**2:
            return lower_band, upper_band, x
        first, last = isqrt(lo - 1) + 1, min(isqrt(hi), LIMIT)
        if first <= min(last, OLD_LIMIT):
            lower_band[x] = first, min(last, OLD_LIMIT)
        if max(first, OLD_LIMIT + 1) <= last:
            upper_band[x] = max(first, OLD_LIMIT + 1), last


def read_counts(filename, input_column, first_column, second_column):
    rows = {}
    with (BASE / filename).open(newline='') as source:
        for row in csv.DictReader(source):
            x = int(row[input_column])
            if x in rows:
                raise ValueError(f'Duplicate input {x} in {filename}')
            a, b = int(row[first_column]), int(row[second_column])
            if a != b:
                raise ValueError(f'Prime counts disagree at input {x}')
            roots = (int(row['first_root']), int(row['last_root'])) if 'first_root' in row else None
            rows[x] = (a, roots)
    return rows


def verify():
    if not __debug__:
        raise RuntimeError('Run without -O so the exact-prefix checks are active.')
    prefix = read_prefix(BASE / 'prefix.csv')
    if any(isqrt(v)**2 == v for v in prefix):
        raise ValueError('Square in the exact input prefix')
    old, new, stop = candidates(prefix, count_bounds, 128)
    if (old, new, stop) != candidates(prefix, enclosure, 192):
        raise ValueError('The two interval implementations produce different candidates')
    if stop != 10001 or enclosure(stop - 1)[1] >= LIMIT**2 or isqrt(enclosure(stop)[0] - 1) != LIMIT:
        raise ValueError('The cutoff does not certify the stated input and root ranges')
    earlier = read_counts('diagonal-exact.csv', 'y', 'gourdon', 'deleglise_rivat')
    added = read_counts('diagonal-band.csv', 'x', 'gourdon_9_1', 'deleglise_rivat_7_10')
    for expected, values in [(old, earlier), (new, added)]:
        if expected.keys() != values.keys():
            raise ValueError('The exact ledger does not cover exactly the required inputs')
        for x, (v, stored) in values.items():
            lo, hi = enclosure(x)
            if not lo <= v <= hi or isqrt(v)**2 == v:
                raise ValueError(f'Interval or nonsquare check failed at {x}')
            if stored is not None and stored != expected[x]:
                raise ValueError(f'Candidate root bounds disagree at {x}')
    return len(prefix), len(old), added, stop


def targeted_counts():
    values = {}
    with (BASE / 'diagonal-targeted.csv').open(newline='') as source:
        for row in csv.DictReader(source):
            x, m, value, difference = (int(row[k]) for k in
                ('x', 'square_root', 'gourdon_9_1', 'difference_from_square'))
            lo, hi = enclosure(x)
            if (x <= 10000 or x in values or not lo <= m*m <= hi or not lo <= value <= hi
                    or value - m*m != difference or isqrt(value)**2 == value):
                raise ValueError(f'Invalid targeted count at {x}')
            values[x] = value
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gourdon', help='recompute the new ledger and eight targeted counts with this binary')
    parser.add_argument('--deleglise-rivat', help='recompute the new ledger with this primecount binary')
    args = parser.parse_args()
    prefix, old, added, stop = verify()
    targeted = targeted_counts()
    for binary, flag in [(args.gourdon, '--gourdon'), (args.deleglise_rivat, '--deleglise-rivat')]:
        if binary:
            values = {x: v for x, (v, _) in added.items()}
            if flag == '--gourdon':
                values.update(targeted)
            for x, v in values.items():
                result = subprocess.check_output([binary, str(x**4), flag, '--threads=1'], text=True)
                if int(result) != v:
                    raise ValueError(f'{flag} failed to reproduce the count at {x}')
    print(f'No square root through {LIMIT:,}. Prefix inputs {prefix:,}. '
          f'Exact candidates in the two bands {old:,} and {len(added):,}. '
          f'First input certified above the squared limit {stop:,}. '
          f'Additional individual nonsquares {len(targeted)}.')


if __name__ == '__main__':
    main()
