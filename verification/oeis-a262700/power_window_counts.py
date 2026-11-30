"""Verify the exact counts at surviving fourth powers and the contiguous exclusion."""
import argparse
import csv
from math import isqrt
from pathlib import Path
import subprocess

from flint import ctx

from audit import enclosure
from polynomial_inputs import archived_counts
from prime_power_windows import FIRST, LAST, enclosures, make_small_pi, segmented_counts
from screen import count_bounds

BASE = Path(__file__).resolve().parent


def candidates(path):
    with path.open(newline='') as stream:
        pairs = [(int(r['x']), int(r['root'])) for r in csv.DictReader(stream)]
    assert pairs == sorted(set(pairs)) and all(FIRST <= x <= LAST for x, _ in pairs)
    result = dict(pairs)
    assert len(result) == len(pairs)
    return result


def previous_counts():
    result = archived_counts()
    sources = [('diagonal-polynomial-inputs.csv', 'x', 'gourdon_9_1'),
               ('diagonal-trillion-samples.csv', 'x', 'pi_x4'),
               ('diagonal-parity-samples.csv', 'x', 'full_count'),
               ('prime-power-exact.csv', 'y', 'gourdon_9_1')]
    for name, argument, field in sources:
        with (BASE/name).open(newline='') as stream:
            for row in csv.DictReader(stream):
                x, value = int(row[argument]), int(row[field])
                assert result.setdefault(x, value) == value
    return result


def recount(binary, flag, x):
    return int(subprocess.check_output([binary, str(x**4), flag, '--threads=1']))


def verify(gourdon=None, deleglise_rivat=None):
    ctx.prec = 192
    roots = candidates(BASE/'power-window-candidates.csv')
    known = previous_counts()
    with (BASE/'power-window-exact.csv').open(newline='') as stream:
        records = list(csv.DictReader(stream))
    assert len({int(r['x']) for r in records}) == len(records)
    independent = 0
    for row in records:
        x = int(row['x'])
        n = int(row['gourdon_9_1'])
        assert FIRST <= x <= LAST and known.setdefault(x, n) == n
        if gourdon:
            assert recount(gourdon, '--gourdon', x) == n
        if row['deleglise_rivat_7_10']:
            assert int(row['deleglise_rivat_7_10']) == n
            if deleglise_rivat:
                assert recount(deleglise_rivat, '--deleglise-rivat', x) == n
            independent += 1
    # Cross-check every known count in this range against all three analytic intervals,
    # including known inputs the analytic test rules out on its own.
    checked = sorted(x for x in known if FIRST <= x <= LAST)
    squares = segmented_counts(FIRST, max(checked))
    small_pi = make_small_pi()
    for x in checked:
        value = known[x]
        broad = enclosure(x)
        assert broad == count_bounds(x)
        strips = enclosures(x, squares[x], small_pi, independent=True)
        assert all(lo <= value <= hi for lo, hi in (broad, *strips))
        assert isqrt(value)**2 < value < (isqrt(value)+1)**2
    refined = candidates(BASE/'refined-power-exclusions.csv')
    assert all(roots.get(x) == m for x, m in refined.items())
    missing = sorted(roots.keys()-known.keys()-refined.keys())
    # The first missing input has just one possible square. Monotonicity then
    # puts the prime counts at all larger inputs above the preceding square.
    first = missing[0]
    lower, upper = enclosure(first)
    m = roots[first]
    assert (m-1)**2 < lower <= m*m <= upper < (m+1)**2
    closest = min((abs(known[x]-m*m), x, known[x]-m*m)
                  for x, m in roots.items() if x in known)
    print(f'{len(roots)} candidates, {len(roots.keys() & known.keys())} excluded by exact counts, '
          f'{len(refined.keys()-known.keys())} further exclusions from the zero-sum difference, '
          f'{len(missing)} open in the band')
    print(f'{len(records)} direct counts in this ledger, {independent} with both algorithms')
    print(f'Every input through {first-1} and every positive root through {m-1} excluded')
    print(f'Closest checked candidate has x={closest[1]}, difference={closest[2]}')
    return first, m, len(missing), closest


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gourdon', type=Path, help='recompute all the recorded Gourdon 9.1 counts')
    parser.add_argument('--deleglise-rivat', type=Path, help='recompute the marked independent counts')
    args = parser.parse_args()
    verify(args.gourdon, args.deleglise_rivat)
