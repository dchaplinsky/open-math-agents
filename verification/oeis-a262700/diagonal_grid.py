"""Verify the exact prime counts from input 10,001 through 17,783."""
import argparse
from array import array
import csv
import ctypes
import gzip
from hashlib import file_digest
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

from flint import arb, ctx

from audit import enclosure
from screen import count_bounds


BASE = Path(__file__).resolve().parent
FIRST, LAST = 10_001, 17_782
STEP = 10**9
ARCHIVE_HASH = '730de52145ba0c3f2cc8481a933cb92cc6da1e7df767e6aa89010a1cb7f5d074'
DIRECT_INPUTS = {10001, 10144, 10380, 11933, 13494, 14000, 15843, 17654, 17782, 17783}
GAP_START, GAP_END = 10_004_000_665_396_021, 10_004_000_665_396_051
FIRST_ROOT = 16_713_675


def reference_values(directory):
    values = {}
    for name in ('1d12.txt.gz', '1d13.txt.gz'):
        with gzip.open(directory / name, 'rt') as source:
            for line in source:
                match = re.match(r'^\s*(\d+)d(\d+)\s+(\d+)\s', line)
                if match:
                    coefficient, exponent, count = map(int, match.groups())
                    block, remainder = divmod(coefficient * 10**exponent, STEP)
                    if remainder or values.setdefault(block, count) != count:
                        raise ValueError(f'Inconsistent reference at {block}')
    if len(values) != 19_000 or max(values) * STEP != 10**17:
        raise ValueError('The two reference tables do not cover the expected endpoints')
    return values


def check_archive(path, endpoints):
    with path.open('rb') as source:
        if file_digest(source, 'sha256').hexdigest() != ARCHIVE_HASH:
            raise ValueError('Unexpected Kulsha archive digest')
    with ZipFile(path) as archive, archive.open('pi.dat') as stream:
        position = cumulative = 0
        for block, expected in sorted(endpoints.items()):
            increments = array('h')
            increments.frombytes(stream.read(2*(block-position)))
            if increments.itemsize != 2 or len(increments) != block-position:
                raise ValueError('Incomplete signed 16-bit difference data')
            if sys.byteorder != 'little':
                increments.byteswap()
            cumulative += sum(increments)
            value = arb(block*STEP).li() + arb(2*cumulative)/3
            nearest = (value + arb(1)/2).floor().unique_fmpz()
            if nearest is None or int(nearest) != expected:
                raise ValueError(f'Decoded endpoint differs at {block} billion')
            position = block


def load_sieve(path):
    if path is None:
        return None
    library = ctypes.CDLL(str(path.resolve()))
    library.primesieve_set_num_threads.argtypes = [ctypes.c_int]
    library.primesieve_set_num_threads.restype = None
    library.primesieve_set_num_threads(1)
    count = library.primesieve_count_primes
    count.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
    count.restype = ctypes.c_uint64
    return count


def check_segment(stored, start, stop, sieve):
    if not stored:
        return None
    expected = int(stored)
    if not 0 <= expected <= max(0, stop-start+1):
        raise ValueError(f'Impossible segment count for [{start}, {stop}]')
    if sieve is not None:
        value = sieve(start, stop) if start <= stop else 0
        if expected != value:
            raise ValueError(f'Segment count differs on [{start}, {stop}]')
    return expected


def check_rows(below, above):
    counts, endpoints = {}, {}
    two_sided = 0
    closest = None
    with (BASE / 'diagonal-grid.csv').open(newline='') as stream:
        for expected_x, row in enumerate(csv.DictReader(stream), FIRST):
            x = int(row['x'])
            n = x**4
            block, offset = divmod(n, STEP)
            if expected_x != x or int(row['block']) != block or x > LAST:
                raise ValueError(f'Unexpected input or block at {expected_x}')
            left, right = int(row['pi_left']), int(row['pi_right'])
            value = int(row['pi_x4'])
            if not 0 < left <= value <= right or right-left > STEP:
                raise ValueError(f'Invalid endpoint counts at {x}')
            for k, v in ((block, left), (block+1, right)):
                if endpoints.setdefault(k, v) != v:
                    raise ValueError(f'Conflicting copies of endpoint {k}')
            lo, hi = enclosure(x)
            if count_bounds(x) != (lo, hi) or not lo <= value <= hi:
                raise ValueError(f'Prime-count enclosures disagree at {x}')
            candidate = isqrt(hi)
            if (candidate-1)**2 >= lo:
                raise ValueError(f'Multiple possible squares at {x}')
            possible = lo <= candidate**2
            if row['candidate_root'] != (str(candidate) if possible else ''):
                raise ValueError(f'Incorrect candidate square at {x}')
            down = check_segment(row['sieved_below'], block*STEP+1, n, below)
            up = check_segment(row['sieved_above'], n+1, (block+1)*STEP, above)
            if ((down is not None) != (possible or 2*offset <= STEP) or
                    (up is not None) != (possible or 2*offset > STEP)):
                raise ValueError(f'Missing or unexpected sieve direction at {x}')
            if ((down is not None and left+down != value) or
                    (up is not None and right-up != value)):
                raise ValueError(f'The endpoint calculation differs at {x}')
            two_sided += possible
            root = isqrt(value)
            near = min((root, root+1), key=lambda m: abs(value-m*m))
            difference = value-near**2
            if difference == 0 or (near, difference) != (int(row['nearest_root']), int(row['signed_difference'])):
                raise ValueError(f'The nearest-square check failed at {x}')
            distance = (abs(difference), x)
            closest = distance if closest is None else min(closest, distance)
            counts[x] = value
    if len(counts) != LAST-FIRST+1 or two_sided != 1268:
        raise ValueError('Incomplete input range or candidate coverage')
    return counts, endpoints, closest


def check_direct(counts, algorithms):
    seen = set()
    with (BASE / 'diagonal-direct.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            x = int(row['x'])
            value = int(row['gourdon_9_1'])
            if x in seen or int(row['deleglise_rivat_7_10']) != value:
                raise ValueError(f'Duplicate or conflicting direct count at {x}')
            if x != LAST+1 and counts.get(x) != value:
                raise ValueError(f'Direct and tabulated counts differ at {x}')
            for binary, option in algorithms:
                if binary is not None:
                    output = subprocess.check_output([binary, str(x**4), option, '--threads=1'], text=True)
                    if int(output) != value:
                        raise ValueError(f'{option} did not reproduce the count at {x}')
            counts[x] = value
            seen.add(x)
    if seen != DIRECT_INPUTS or counts[LAST+1] != 2_623_675_477_387_759:
        raise ValueError('Incomplete independent counts or incorrect stopping value')
    stop = counts[LAST+1]
    if not 51_221_826**2 < stop < 51_221_827**2:
        raise ValueError('The stopping count does not prove the root cutoff')


def check_first_gap(base, sieve):
    if not FIRST**4 < GAP_START < GAP_END < (FIRST+1)**4:
        raise ValueError('Fourth powers do not straddle the full prime gap')
    if sieve is not None:
        checks = [(FIRST**4+1, GAP_START-1, FIRST_ROOT**2-base-1),
                  (GAP_START, GAP_START, 1), (GAP_START+1, GAP_END-1, 0), (GAP_END, GAP_END, 1)]
        for start, stop, expected in checks:
            if sieve(start, stop) != expected:
                raise ValueError(f'Prime gap or prime index differs at {start}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='decode and verify Kulsha pi.zip')
    parser.add_argument('--silva', type=Path, help='directory containing 1d12.txt.gz and 1d13.txt.gz')
    parser.add_argument('--below-library', type=Path, help='re-sieve every recorded lower segment')
    parser.add_argument('--above-library', type=Path, help='re-sieve every recorded upper segment')
    parser.add_argument('--gourdon', help='recompute the ten independent counts using primecount')
    parser.add_argument('--deleglise-rivat', help='recompute the ten independent counts using primecount')
    args = parser.parse_args()
    if args.silva and not args.archive:
        parser.error('--silva requires --archive')
    ctx.prec = 192
    below, above = load_sieve(args.below_library), load_sieve(args.above_library)
    counts, endpoints, closest = check_rows(below, above)
    if args.archive:
        if args.silva:
            for block, value in reference_values(args.silva).items():
                if endpoints.setdefault(block, value) != value:
                    raise ValueError(f'Ledger and Oliveira e Silva differ at {block}')
        check_archive(args.archive, endpoints)
    check_direct(counts, [(args.gourdon, '--gourdon'), (args.deleglise_rivat, '--deleglise-rivat')])
    check_first_gap(counts[FIRST], below or above)
    print(f'All {len(counts):,} new inputs through {LAST+1:,} miss. Root cutoff 51,221,826.')
    print(f'Closest in the table extension is x={closest[1]:,} with distance {closest[0]:,}.')


if __name__ == '__main__':
    main()
