"""Recheck the additional exclusions with direct interval sine and cosine at every certified zero."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import json
from pathlib import Path

from flint import arb, ctx

from certify_zeros import COUNT, CUT, RADIUS, SCALE, read_centers
from integrated_bounds import tighten
from zero_screen import interval_from_zero_sum, low_sum


def enclosures(centers):
    scale = arb(SCALE)
    for q in centers:
        yield arb(q-RADIUS).union(arb(q+RADIUS))/scale


def initialize(centers, reciprocal_upper, integrated=False):
    global CENTERS, RECIPROCALS, INTEGRATED
    ctx.prec = 128
    CENTERS = centers
    INTEGRATED = integrated
    RECIPROCALS = arb(reciprocal_upper)/2**48


def direct(row):
    z, x, y, required = row
    signed = low_sum(enclosures(CENTERS), arb(y**4).log(), y*y)
    lower, upper = interval_from_zero_sum(y, signed, RECIPROCALS, CUT, 128)
    if INTEGRATED:
        lower, upper = tighten(y**4,lower,upper,17)
    if lower <= required <= upper:
        raise ArithmeticError(f'Direct sum did not exclude the target at z={z}')
    return z, x, y, required, lower, upper


def read_intervals(path):
    with path.open(newline='') as stream:
        return {int(row['z']): {k:int(v) for k,v in row.items()} for row in csv.DictReader(stream)}


def run(args):
    if json.loads(args.certificate.read_text())['disjoint_sign_changes'] != COUNT:
        raise ValueError('Complete zero isolation is required')
    centers = read_centers(args.table)
    small, large = read_intervals(args.small), read_intervals(args.large)
    assert set(small) == set(large)
    cases = []
    for z, v in large.items():
        if v['excluded'] and not small[z]['excluded']:
            cases.append((z, v['x'], v['y'], v['required']))
    ctx.prec = 128
    b1 = sum((1/g for g in enclosures(centers)), arb(0))
    up = int((b1*2**48).upper().ceil().unique_fmpz())
    with ProcessPoolExecutor(args.workers, initializer=initialize, initargs=(centers,up,args.integrated)) as pool:
        rows = list(pool.map(direct,cases))
    with args.output.open('w', newline='') as stream:
        w = csv.writer(stream, lineterminator='\n')
        w.writerow(('z','x','y','required','lower','upper'))
        w.writerows(rows)
    print(f'Direct ball sums confirmed {len(rows)} additional exclusions.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('table','certificate','small','large','output'):
        p.add_argument('--'+name, required=True, type=Path)
    p.add_argument('--integrated',action='store_true',help='Use the integrated explicit formula for the partial-summation term.')
    p.add_argument('--workers', type=int, default=1)
    run(p.parse_args())
