"""Verify the quartic square exclusions in the selected contiguous band."""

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
BANDS = {
    19_002: (START, END, 'diagonal-bit-extension.csv', 6, 58_288_296,
             {1: 84, 2: 34, 3: 18, 4: 13, 5: 1, 6: 3, 7: 1}),
    21_001: (19_003, 21_000, 'diagonal-parity-extension.csv', 8, 70_827_982,
             {1: 141, 2: 82, 3: 50, 4: 19, 5: 5, 6: 2, 7: 5, 8: 1}),
    22_002: (21_002, 22_001, 'diagonal-window-extension.csv', 8, 77_554_370,
             {1: 68, 2: 44, 3: 23, 4: 11, 5: 2, 6: 2, 7: 1, 10: 1}),
}


def possible_square(x):
    lo, hi = enclosure(x)
    if (lo, hi) != count_bounds(x):
        raise ValueError(f'The two analytic bounds disagree at {x}')
    m = isqrt(hi)
    if (m-1)**2 >= lo:
        raise ValueError(f'The interval at {x} admits more than one candidate')
    return lo, hi, m if lo <= m*m else None


def verify(gourdon=None, deleglise_rivat=None, through=19_002):
    start, end, ledger_name, check_closest, next_root, histogram = BANDS[through]
    boundary = {start, end-1, end}
    with (BASE/'diagonal-trillion-samples.csv').open(newline='') as stream:
        archived = {int(r['x']): int(r['pi_x4']) for r in csv.DictReader(stream)}
    with (BASE/'diagonal-targeted.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            x, count = int(row['x']), int(row['gourdon_9_1'])
            if archived.setdefault(x, count) != count:
                raise ValueError(f'Archived counts disagree at {x}')
    with (BASE/ledger_name).open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    ledger = {int(r['x']): r for r in rows}
    if len(ledger) != len(rows):
        raise ValueError('The exact-count ledger contains a duplicate')
    differences = {}
    checked = set()
    direct = set()
    for x in range(start, end+1):
        lo, hi, m = possible_square(x)
        if m is None and x not in boundary:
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
    closest = sorted(differences, key=lambda x: abs(differences[x]))[:check_closest]
    required = boundary | set(closest) | {min(differences), max(differences)}
    if direct != ledger.keys() or not required <= checked:
        raise ValueError('The direct counts or independent checks are incomplete')
    low_bits = Counter((abs(v) & -abs(v)).bit_length() for v in differences.values())
    if low_bits != histogram:
        raise ValueError('The bit-separation histogram has changed')
    if possible_square(end+1)[2] is not None:
        raise ValueError('Unexpected square candidate at the upper boundary')
    lo, _, root = possible_square(end+2)
    excluded_root = isqrt(lo-1)
    if root != next_root or excluded_root != root-1:
        raise ValueError('The first unresolved input or root has changed')
    return len(differences), len(direct), len(checked), closest[0], differences[closest[0]], excluded_root


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, choices=sorted(BANDS), default=19_002,
                        help='upper input of the band to verify')
    parser.add_argument('--gourdon', help='recompute every row with this primecount binary')
    parser.add_argument('--deleglise-rivat', help='recompute every row with this primecount binary')
    args = parser.parse_args()
    ctx.prec = 192
    candidates, direct, checked, near, delta, excluded = verify(args.gourdon, args.deleglise_rivat, args.through)
    print(f'{candidates} analytic candidates, {direct} direct counts, {checked} dual counts')
    print(f'Closest candidate at {near} has count minus square {delta:+,}.')
    print(f'Every input through {args.through:,} and every positive root through {excluded:,} is excluded.')
