"""Certify consecutive square-root differences and detect surviving arithmetic progressions."""
import argparse
import csv
from hashlib import sha256
from math import isqrt
from pathlib import Path

from flint import ctx

from power_window_counts import candidates, previous_counts
from prime_power_windows import LAST, enclosures, make_small_pi, prime_count_library, segmented_counts, verify_primitive

BASE = Path(__file__).resolve().parent
SCALE = 10**9


def root_intervals(known, library):
    """Integer endpoints enclose SCALE times the real square root at each input."""
    first_table = 10_000
    pi2 = (prime_count_library(library) if library else
           segmented_counts(first_table, LAST).__getitem__)
    small_pi = make_small_pi()
    lows, highs = [0, 0], [0, 0]
    digest = sha256()
    for x in range(2, LAST + 1):
        if x < first_table:
            lower = upper = known[x]
        else:
            pair = enclosures(x, pi2(x), small_pi, independent=library is None)
            lower = max(lo for lo, _ in pair)
            upper = min(hi for _, hi in pair)
            assert x not in known or lower <= known[x] <= upper
        assert 0 < lower <= upper
        lo = isqrt(SCALE**2 * lower)
        hi = isqrt(SCALE**2 * upper - 1) + 1
        assert lo**2 <= SCALE**2 * lower < (lo+1)**2
        assert (hi-1)**2 < SCALE**2 * upper <= hi**2
        lows.append(lo)
        highs.append(hi)
        for endpoint in (lo, hi):
            digest.update(endpoint.to_bytes(8, 'big'))
    return lows, highs, digest.hexdigest()


def certified_blocks(lows, highs):
    """Cover every translated window by a run with certified distance from integers."""
    distances = []
    for lo, hi in zip(lows, highs):
        if (lo+SCALE-1)//SCALE <= hi//SCALE:
            distances.append(0)
        else:
            distances.append(min(lo % SCALE, (-hi) % SCALE))
    for denominator, run, expected in ((8, 1, 6), (4, 1, 28), (4, 2, 101), (4, 3, 136)):
        begins = [x for x in range(2, LAST-run+2)
                  if all(denominator*distances[y] >= SCALE for y in range(x, x+run))]
        # A window of length H has H-run+1 possible starts for the inner run.
        # The sentinels include initial and terminal windows in the same check.
        stops = [1, *begins, LAST-run+2]
        longest_gap = max(right-left-1 for left, right in zip(stops, stops[1:]))
        assert longest_gap + run == expected
        print(f'Every {expected} inputs contain a run of {run} with root distance at least 1/{denominator}')


def curvature(known, library):
    lows, highs, digest = root_intervals(known, library)
    # Compute separate minimum and maximum bounds to allow the three true
    # counts in each comparison to take any values inside their intervals.
    lower = min((lows[x]+lows[x+2]-2*highs[x+1], x) for x in range(2, LAST-1))
    upper = max((highs[x]+highs[x+2]-2*lows[x+1], x) for x in range(2, LAST-1))
    assert lower == (18_664_816, 47_570) and upper == (670_555_557, 3)
    assert 0 < lower[0] <= upper[0] < SCALE
    print(f'{LAST-3:,} consecutive triples, lower endpoint {lower}, upper endpoint {upper}')
    assert digest == '82dba8d82539d28d63f2d49133bd391ab1a1b07e6f6d5c43a1951391caa73bc1'
    print('Scaled root interval SHA-256', digest)
    certified_blocks(lows, highs)
    return digest


def progressions(directory, known):
    raw = candidates(directory/'power-window-candidates.csv')
    refined = candidates(directory/'refined-power-exclusions.csv')
    assert all(raw[x] == m for x, m in refined.items())
    for row in csv.DictReader((directory/'power-window-exact.csv').open()):
        x, n = int(row['x']), int(row['gourdon_9_1'])
        assert known.setdefault(x, n) == n
    assert all(isqrt(n)**2 < n < (isqrt(n)+1)**2 for n in known.values())
    open_inputs = raw.keys() - refined.keys() - known.keys()
    # Below the first table entry every input is already excluded by the
    # contiguous verifier. Above it the unfiltered list is exhaustive.
    assert min(raw) == 22_030 and min(open_inputs) > 22_030
    for step in (1, 3, 4, 6, 8):
        starts = {x for x in raw if x+step in raw and x+2*step in raw}
        unexcluded = [x for x in starts if {x, x+step, x+2*step} <= open_inputs]
        print(f'Step {step}, {len(starts)} triples before exact and refined counts, '
              f'{len(unexcluded)} remaining')
        assert len(starts) == (26 if step == 8 else 0) and not unexcluded
    return min(x for x in open_inputs if x+1 in open_inputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library', type=Path, help='use libprimecount and FLINT integer roots')
    parser.add_argument('--directory', type=Path, default=BASE)
    parser.add_argument('--bits', type=int, default=192)
    args = parser.parse_args()
    if not __debug__ or args.bits < 128:
        parser.error('Verification requires assertions and at least 128 bits')
    ctx.prec = args.bits
    verify_primitive()
    known = previous_counts()
    curvature(known, args.library)
    print('First neighboring pair still open in this ledger starts at', progressions(args.directory, known))


if __name__ == '__main__':
    main()
