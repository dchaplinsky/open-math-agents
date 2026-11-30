"""Combine certified slope windows with modular tests and exact ordinary prime counts."""

import argparse
import csv
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess

from flint import ctx

from audit import enclosure
from reduced_slopes import LIMIT
from slope_zero_windows import read_slopes

BASE = Path(__file__).resolve().parent


def verify(gourdon=None, deleglise_rivat=None, parity=None):
    ctx.prec = 192
    rows = read_slopes()
    by_input = {}
    for p,q,x,m in rows:
        assert 1 <= p <= LIMIT and q > 0 and gcd(p,q) == 1 and q*m == p*x
        assert x not in by_input
        by_input[x] = m
    certificate=json.loads((BASE/'slope-zero-certificate.json').read_text())
    ruled={int(x) for x in certificate['result']['analytic_exclusions']}
    assert ruled <= by_input.keys()
    with (BASE/'reduced-slope-checks.csv').open(newline='') as stream:
        measured=list(csv.DictReader(stream))
    assert len({int(row['x']) for row in measured}) == len(measured)
    for row in measured:
        x=int(row['x'])
        m=by_input[x]
        bit=row['divisor_sum_parity']
        if bit:
            b=int(bit)
            assert b in (0,1)
            if parity:
                assert int(subprocess.check_output([parity,str(x**4)])) == b
            if b!=m%2:
                ruled.add(x)
        if row['gourdon_9_1']:
            n=int(row['gourdon_9_1'])
            lo,hi=enclosure(x)
            assert lo<=n<=hi and isqrt(n)**2<n<(isqrt(n)+1)**2
            assert not bit or n%2==int(bit)
            if gourdon:
                assert int(subprocess.check_output([gourdon,str(x**4),'--gourdon','--threads=1'])) == n
            ruled.add(x)
        if row['deleglise_rivat_7_10']:
            assert row['gourdon_9_1'] == row['deleglise_rivat_7_10']
            if deleglise_rivat:
                assert int(subprocess.check_output([deleglise_rivat,str(x**4),'--deleglise-rivat','--threads=1'])) == int(row['deleglise_rivat_7_10'])
    remaining=[row for row in rows if row[2] not in ruled]
    print(f'{len(rows)} initial pairs; {len(ruled)} eliminated; {len(remaining)} remain')
    if remaining:
        p,q,x,m=remaining[0]
        print(f'Every solution has reduced numerator at least {p:,}. First surviving pair x={x:,}, m={m:,}, slope={p}/{q}.')
    return remaining


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled to verify the certificate.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gourdon',type=Path)
    parser.add_argument('--deleglise-rivat',type=Path)
    parser.add_argument('--parity',type=Path)
    args=parser.parse_args()
    verify(args.gourdon,args.deleglise_rivat,args.parity)
