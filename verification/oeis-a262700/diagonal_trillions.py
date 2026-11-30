"""Verify the sampled prime counts at fourth powers between 18,002 and 31,622."""
import argparse
import csv
import gzip
from hashlib import file_digest
from math import isqrt
from pathlib import Path
import re
import subprocess

from flint import ctx

from audit import enclosure
from diagonal_grid import load_sieve
from screen import count_bounds


BASE = Path(__file__).resolve().parent
STEP = 10**12
GRID_SHA256 = 'a20c7fd46142c404a266de06f63f0d343061cb1e09326a8130fbe9ed693e1cd7'


def check_grid(path, anchors, silva):
    expected = dict(anchors)
    coarse = set()
    if silva:
        with gzip.open(silva, 'rt') as stream:
            for line in stream:
                match = re.match(r'^\s*(\d+)d14\s+(\d+)\s', line)
                if match is None:
                    continue
                i, value = map(int, match.groups())
                k = i*100
                if k < 100_000:
                    continue
                if k in coarse or expected.setdefault(k, value) != value:
                    raise ValueError(f'Inconsistent reference at {k} trillion')
                coarse.add(k)
        if coarse != set(range(100_000, 1_000_001, 100)):
            raise ValueError('Incomplete coarse reference')
    with path.open('rb') as stream:
        if file_digest(stream, 'sha256').hexdigest() != GRID_SHA256:
            raise ValueError('Unexpected trillion-step table digest')
    next_k = 100_000
    with path.open() as stream:
        for line in stream:
            fields = line.split()
            if not fields or not fields[0].isdigit():
                continue
            t, value = map(int, fields[:2])
            if t != next_k*STEP or expected.pop(next_k, value) != value:
                raise ValueError(f'Grid mismatch at {t}')
            next_k += 1
    if next_k != 1_000_001 or expected:
        raise ValueError('Incomplete trillion-step table')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--grid', type=Path, help='Kulsha table 17(12)18.txt')
    parser.add_argument('--silva', type=Path, help='Oliveira e Silva table 1d14.txt.gz')
    parser.add_argument('--sieve-library', type=Path, action='append', default=[])
    parser.add_argument('--gourdon', help='recompute the direct counts with this executable')
    parser.add_argument('--deleglise-rivat', help='recompute the direct counts with this executable')
    args = parser.parse_args()
    if args.silva and not args.grid:
        parser.error('--silva requires the trillion-step --grid')
    ctx.prec = 192
    sieves = [load_sieve(path) for path in args.sieve_library]
    anchors, seen = {}, set()
    totals = {'direct Gourdon 9.1': 0, 'two segment sieves': 0, 'published grid': 0}
    with (BASE/'diagonal-trillion-samples.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            x, value = int(row['x']), int(row['pi_x4'])
            method, t = row['method'], x**4
            if not 18_002 <= x <= 31_622 or x in seen or method not in totals:
                raise ValueError(f'Unexpected record at {x}')
            seen.add(x)
            totals[method] += 1
            lo, hi = count_bounds(x)
            if (lo, hi) != enclosure(x) or not lo <= value <= hi or isqrt(value)**2 == value:
                raise ValueError(f'Invalid nonsquare check at {x}')
            if method == 'direct Gourdon 9.1':
                if int(row['deleglise_rivat_7_10']) != value:
                    raise ValueError(f'The two direct counts differ at {x}')
                for binary, flag in ((args.gourdon, '--gourdon'), (args.deleglise_rivat, '--deleglise-rivat')):
                    if binary and value != int(subprocess.check_output([binary, str(t), flag, '--threads=1'])):
                        raise ValueError(f'Direct count differs at {x}')
                continue
            k, anchor, delta = (int(row[key]) for key in ('anchor_trillions','anchor_count','local_difference'))
            a = k*STEP
            if (k != (t+STEP//2)//STEP or anchors.setdefault(k, anchor) != anchor
                    or anchor+delta != value or abs(t-a) > 2*10**9
                    or (t == a) != (method == 'published grid')
                    or not min(0,t-a) <= delta <= max(0,t-a)):
                raise ValueError(f'Invalid anchor or segment at {x}')
            for sieve in sieves:
                local = sieve(a+1,t) if t>a else -sieve(t+1,a) if a>t else 0
                if local != delta:
                    raise ValueError(f'Re-sieved count differs at {x}')
    if totals != {'direct Gourdon 9.1': 16, 'two segment sieves': 8, 'published grid': 13}:
        raise ValueError('Incomplete sample')
    if args.grid:
        check_grid(args.grid, anchors, args.silva)
    print(f'{len(seen)} individual inputs excluded.')


if __name__ == '__main__':
    main()
