"""Verify the quartic square exclusions from 18,105 to the first unresolved input."""

import argparse
from collections import Counter
import csv
from math import isqrt
from pathlib import Path
import subprocess

from flint import ctx

from audit import enclosure
from screen import count_bounds


BASE = Path(__file__).resolve().parent
START = 18_105
END = 19_001
BOUNDARY = {START, END-1, END}


def possible_square(x):
    lo, hi = enclosure(x)
    if (lo, hi) != count_bounds(x):
        raise ValueError(f'The two analytic bounds disagree at {x}')
    m = isqrt(hi)
    if (m-1)**2 >= lo:
        raise ValueError(f'The interval at {x} admits more than one candidate')
    return lo, hi, m if lo <= m*m else None


def verify(gourdon=None, deleglise_rivat=None):
    with (BASE/'diagonal-trillion-samples.csv').open(newline='') as stream:
        archived = {int(r['x']): int(r['pi_x4']) for r in csv.DictReader(stream)}
    with (BASE/'diagonal-bit-extension.csv').open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    ledger = {int(r['x']): r for r in rows}
    if len(ledger) != len(rows):
        raise ValueError('The exact-count ledger contains a duplicate')
    differences = {}
    checked = set()
    direct = set()
    for x in range(START, END+1):
        lo, hi, m = possible_square(x)
        if m is None and x not in BOUNDARY:
            continue
        row = ledger[x]
        direct.add(x)
        n = int(row['gourdon_9_1'])
        if (row['candidate_root'] != ('' if m is None else str(m)) or not lo <= n <= hi
                or isqrt(n)**2 == n or archived.get(x, n) != n):
            raise ValueError(f'Invalid count at {x}')
        if m is not None:
            differences[x] = n-m*m
        if row['deleglise_rivat_7_10']:
            if int(row['deleglise_rivat_7_10']) != n:
                raise ValueError(f'The recorded exact counts differ at {x}')
            checked.add(x)
        for binary, flag in ((gourdon, '--gourdon'), (deleglise_rivat, '--deleglise-rivat')):
            if binary and int(subprocess.check_output([binary, str(x**4), flag, '--threads=1'])) != n:
                raise ValueError(f'{flag} disagrees with the ledger at {x}')
    closest = sorted(differences, key=lambda x: abs(differences[x]))[:6]
    required = BOUNDARY | set(closest) | {min(differences), max(differences)}
    if direct != ledger.keys() or not required <= checked:
        raise ValueError('The direct counts or independent checks are incomplete')
    low_bits = Counter((abs(v) & -abs(v)).bit_length() for v in differences.values())
    if low_bits != {1: 84, 2: 34, 3: 18, 4: 13, 5: 1, 6: 3, 7: 1}:
        raise ValueError('The bit-separation histogram has changed')
    if possible_square(END+1)[2] is not None:
        raise ValueError('Unexpected square candidate at the upper boundary')
    lo, _, root = possible_square(END+2)
    excluded_root = isqrt(lo-1)
    if root != 58_288_296 or excluded_root != root-1:
        raise ValueError('The first unresolved input or root has changed')
    return len(differences), len(direct), len(checked), closest[0], differences[closest[0]], excluded_root


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gourdon', help='recompute every row with this primecount binary')
    parser.add_argument('--deleglise-rivat', help='recompute every row with this primecount binary')
    args = parser.parse_args()
    ctx.prec = 192
    candidates, direct, checked, near, delta, excluded = verify(args.gourdon, args.deleglise_rivat)
    print(f'{candidates} analytic candidates, {direct} direct counts, {checked} dual counts')
    print(f'Closest candidate at {near} has count minus square {delta:+,}.')
    print(f'Every input through {END+1:,} and every positive root through {excluded:,} is excluded.')
