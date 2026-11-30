"""Prove completeness and isolate zeros suggested by Odlyzko's zeros6 table using FLINT."""
from array import array
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path

from flint import acb, arb, ctx


TABLE_DIGEST = '6acacb4707c429bf368f32823a8eef0e0737b6318d3e144c78975a4986d155da'
COUNT = 2_001_052
CUT = 1_132_491
SCALE = 10**9
RADIUS = 100  # integer units of 10^-9


def read_centers(path):
    if sha256(path.read_bytes()).hexdigest() != TABLE_DIGEST:
        raise ValueError('Unexpected compressed zero table')
    centers = array('q')
    previous = 0
    with gzip.open(path, 'rt', encoding='ascii') as stream:
        for line in stream:
            whole, decimal = line.strip().split('.')
            if not decimal.isdigit() or len(decimal) > 9:
                raise ValueError('Unexpected decimal format')
            value = int(whole)*SCALE + int(decimal.ljust(9, '0'))
            if value - RADIUS <= previous + RADIUS:
                raise ValueError('Zero brackets overlap or appear out of order')
            centers.append(value)
            previous = value
    if len(centers) != COUNT or centers[0]-RADIUS <= 14*SCALE or centers[-1]+RADIUS >= CUT*SCALE:
        raise ValueError('Unexpected zero count or cutoff')
    return centers


def hardy_sign(t, log_pi):
    half_t = t/2
    theta = acb(arb(1)/4, half_t).lgamma().imag - half_t*log_pi
    sine, cosine = theta.sin_cos()
    zeta = acb(arb(1)/2, t).zeta()
    value = cosine*zeta.real - sine*zeta.imag
    if value > 0:
        return 1
    if value < 0:
        return -1
    raise ArithmeticError(f'Hardy Z sign was indeterminate at {t}')


def certify_block(task):
    start, centers = task
    ctx.prec = 72
    scale = arb(SCALE)
    log_pi = arb.pi().log()
    for offset, q in enumerate(centers):
        lo = hardy_sign((q-RADIUS)/scale, log_pi)
        hi = hardy_sign((q+RADIUS)/scale, log_pi)
        if lo*hi != -1:
            raise ArithmeticError(f'Bracket {start+offset+1} did not change sign')
    return len(centers)


def certify(path, output, workers):
    centers = read_centers(path)
    ctx.prec = 96
    exact = arb(CUT).zeta_nzeros().unique_fmpz()
    if exact is None or int(exact) != COUNT:
        raise ArithmeticError('FLINT zero count at the cutoff disagrees')
    blocks = ((i, centers[i:i+2000]) for i in range(0, len(centers), 2000))
    checked = 0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for size in pool.map(certify_block, blocks):
            checked += size
            if checked % 200_000 == 0:
                print(f'{checked:,} distinct sign changes certified', flush=True)
    if checked != COUNT:
        raise ArithmeticError('Incomplete bracket verification')
    result = dict(compressed_sha256=TABLE_DIGEST, cutoff=CUT, exact_zero_count=int(exact),
                  disjoint_sign_changes=checked, ordinate_scale=SCALE, radius_in_units=RADIUS)
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(f'{checked:,} disjoint sign changes match the exact zero count at {CUT:,}.', flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--table', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--workers', type=int, default=1)
    opts = p.parse_args()
    certify(opts.table, opts.output, opts.workers)
