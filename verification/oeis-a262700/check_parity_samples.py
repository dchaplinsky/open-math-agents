"""Check actual prime-count parities, the analytic square candidates and reference counts."""

import argparse
import csv
from math import isqrt
from pathlib import Path
import subprocess

from flint import ctx

from diagonal_bits import possible_square


BASE = Path(__file__).resolve().parent
PUBLISHED = {65_536: 425_656_284_035_217_743, 100_000: 2_220_819_602_560_918_840}


def verify(parity=None, gourdon=None):
    with (BASE / 'diagonal-parity-extension.csv').open(newline='') as stream:
        band = {int(r['x']): int(r['gourdon_9_1']) for r in csv.DictReader(stream)}
    with (BASE / 'diagonal-parity-samples.csv').open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    exclusions = []
    inputs = []
    for row in rows:
        x = int(row['x'])
        bit = int(row['prime_parity'])
        count = int(row['full_count'])
        source = row['full_count_source']
        inputs.append(x)
        if bit != count % 2 or isqrt(count)**2 == count:
            raise ValueError(f'Invalid parity or unexpected square count at {x}')
        if x in PUBLISHED:
            if source != 'OEIS' or row['candidate_root'] or count != PUBLISHED[x]:
                raise ValueError(f'The published prime count has changed at {x}')
        else:
            lo, hi, root = possible_square(x)
            if (source != 'Gourdon 9.1' or root is None or root != int(row['candidate_root'])
                    or not lo <= count <= hi or band.get(x, count) != count):
                raise ValueError(f'Invalid candidate or numerical enclosure at {x}')
            if bit != root % 2:
                exclusions.append(x)
            if gourdon:
                result = subprocess.check_output([gourdon, str(x**4), '--gourdon', '--threads=1'])
                if int(result) != count:
                    raise ValueError(f'Exact Gourdon count differs at {x}')
        if parity and int(subprocess.check_output([parity, str(x**4)])) != bit:
            raise ValueError(f'Independent factor-pair calculation differs at {x}')
    required = {19_003, 19_005, 19_011, 19_022, 19_035, 19_040, *PUBLISHED}
    band_candidates = {x for x in range(55_001, 55_081) if possible_square(x)[2] is not None}
    if {x for x in inputs if 55_001 <= x <= 55_080} != band_candidates:
        raise ValueError('The separate interval has a missing or unexpected candidate')
    if inputs != sorted(set(inputs)) or not required <= set(inputs):
        raise ValueError('Missing, duplicate or unordered sample')
    return len(rows), exclusions


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parity', help='recompute every bit with the compiled quartic_parity program')
    parser.add_argument('--gourdon', help='recompute the Gourdon full-count reference rows with this binary')
    args = parser.parse_args()
    ctx.prec = 192
    samples, exclusions = verify(args.parity, args.gourdon)
    print(f'{samples} parity checks. A parity mismatch excludes inputs {", ".join(map(str, exclusions))}.')
