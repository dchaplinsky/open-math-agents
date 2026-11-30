"""Screen square hits by the numerator of m/x in lowest terms."""

import argparse
import csv
from math import gcd, isqrt
from pathlib import Path

from flint import ctx

from audit import enclosure
from power_window_counts import candidates
from screen import count_bounds

LIMIT = 150_000
PREFIX = 23_074
BAND_END = 56_234


def scan(directory, independent=False):
    """Use either input enumeration or reduced denominators and their multiples."""
    strict = candidates(directory/'power-window-candidates.csv')
    ctx.prec = 192 if independent else 128
    result = []
    for x, m in strict.items():
        d = gcd(x, m)
        if x > PREFIX and m//d <= LIMIT:
            result.append((m//d, x//d, x, m))
    if independent:
        # x = q*d and m = p*d. The Chebyshev bound gives q*x < 11*p.
        for q in range(1, (11*LIMIT-1)//(BAND_END+1)+1):
            for d in range(BAND_END//q+1, (11*LIMIT-1)//(q*q)+1):
                x = q*d
                lo, hi = enclosure(x)
                for p in range(isqrt((lo-1)//(d*d))+1, min(LIMIT, isqrt(hi//(d*d)))+1):
                    if gcd(p, q) == 1:
                        result.append((p, q, x, p*d))
    else:
        for x in range(BAND_END+1, 11*LIMIT):
            lo, hi = count_bounds(x)
            first, last = isqrt(lo-1)+1, isqrt(hi)
            for m in range(first, last+1):
                d = gcd(x, m)
                p = m//d
                if p <= LIMIT:
                    result.append((p, x//d, x, m))
    assert len(result) == len(set(result))
    return sorted(result)


def write_rows(path, rows):
    with path.open('w', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['numerator', 'denominator', 'x', 'root'])
        writer.writerows(rows)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled to verify the certificate.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent', action='store_true')
    parser.add_argument('--source', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = scan(args.source, args.independent)
    if args.output:
        write_rows(args.output, rows)
    else:
        with (args.source/'reduced-slope-candidates.csv').open(newline='') as source:
            recorded = [tuple(int(v) for v in row.values()) for row in csv.DictReader(source)]
        assert recorded == rows
    print(f'{len(rows)} pairs with reduced numerator through {LIMIT:,}')
    print(f'First by numerator: {rows[:3]}')
