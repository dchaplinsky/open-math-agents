"""Reproduce the two-million-input numerical search for square prime counts."""
import argparse
import csv
import ctypes
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from statistics import median

import finufft
import numpy as np
from flint import arb, ctx, fmpz

from certify_zeros import SCALE as LOW_SCALE, read_centers

BASE = Path(__file__).resolve().parent
FIRST, LAST = 22_030, 2_000_000
BREAKS = (FIRST, 56_235, 80_001, 100_001, 150_001, 250_001, 500_001, 1_000_001, LAST+1)


def sum_low(ordinates, logs, threads):
    midpoint = (logs[0]+logs[-1])/2
    offsets = logs-midpoint
    rho = .5+1j*ordinates
    weights = np.exp(1j*midpoint*ordinates)/rho

    def transform(points, strength):
        return finufft.nufft1d3(points, strength, offsets, eps=2e-11, nthreads=threads, isign=1).real

    main = transform(ordinates, weights)
    k = 16_384
    second = weights[:k]/rho[:k]
    s2, s3 = transform(ordinates[:k], np.stack((second, second/rho[:k])))
    result = 2*(main+s2/logs+2*s3/logs**2)
    for i in np.linspace(0, len(logs)-1, 12, dtype=int):
        L = logs[i]
        terms = np.exp(1j*L*ordinates)/rho
        next_terms = terms[:k]/(rho[:k]*L)
        direct = terms.sum()+next_terms.sum()+2*(next_terms/(rho[:k]*L)).sum()
        assert abs(2*direct.real-result[i]) < 2e-7
    return result


def high_groups(paths, group_size):
    previous = 1_132_491
    count = 0
    pieces = []
    for path in paths:
        data = json.loads((path/'certificate.json').read_text())
        assert data['start'] == previous and data['scale'] == 2**14
        for row in data['segments']:
            assert row['start'] == previous
            previous = row['stop']
            pieces.append((path/row['file'], row))
            count += row['brackets']
            if count >= group_size:
                yield pieces
                pieces, count = [], 0
        assert previous == data['stop']
    if pieces:
        yield pieces
    assert previous == 44_000_000


def sum_high(paths, logs, threads, group_size):
    midpoint = (logs[0]+logs[-1])/2
    offsets = logs-midpoint
    total = np.zeros(len(logs))
    positions = [101, 24000, 300000, len(logs)-321]
    direct = np.zeros(len(positions))
    count = 0
    for group in high_groups(paths, group_size):
        parts = []
        for path, row in group:
            data = path.read_bytes()
            assert sha256(data).hexdigest() == row['sha256']
            ticks = np.frombuffer(data, dtype='<u8')
            assert len(ticks) == row['brackets']
            parts.append(ticks.astype(float)/2**14)
        ordinates = np.concatenate(parts)
        count += len(ordinates)
        middle = (ordinates[0]+ordinates[-1])/2
        rho = .5+1j*ordinates
        weights = np.exp(1j*ordinates*midpoint)/rho
        z = finufft.nufft1d3(ordinates-middle, weights, offsets, eps=2e-11, nthreads=threads, isign=1)
        total += 2*(np.exp(1j*middle*offsets)*z).real
        for j, i in enumerate(positions):
            direct[j] += 2*(np.exp(1j*logs[i]*ordinates)/rho).real.sum()
    assert count == 99_076_598 and np.max(np.abs(total[positions]-direct)) < 2e-6
    return total


def rough_roots(library, phases):
    f64 = np.ctypeslib.ndpointer(np.float64, flags='C_CONTIGUOUS')
    u64 = np.ctypeslib.ndpointer(np.uint64, flags='C_CONTIGUOUS')
    estimate = ctypes.CDLL(str(library.resolve())).residuals
    estimate.argtypes = [ctypes.c_uint32, ctypes.c_size_t, f64, u64, f64]
    estimate.restype = None
    roots = np.empty(len(phases), dtype=np.uint64)
    offsets = np.empty(len(phases), dtype=np.float64)
    estimate(FIRST, len(phases), phases, roots, offsets)
    assert np.all(np.isfinite(offsets)) and np.all(roots>0)
    return roots, offsets


def check_ranking(phases, roots, offsets, primecount, source):
    ctx.prec = 192
    library = ctypes.CDLL(str(primecount.resolve()))
    library.primecount_set_num_threads(1)
    library.primecount_pi.argtypes = [ctypes.c_int64]
    library.primecount_pi.restype = ctypes.c_int64
    pi = lru_cache(maxsize=None)(lambda n: library.primecount_pi(n))
    with (source/'wide-search-controls.csv').open() as stream:
        known = {int(r['x']): int(r['prime_count']) for r in csv.DictReader(stream)}
    selected = set(known) | set(np.flatnonzero(np.abs(offsets)<.010)+FIRST)
    for a,b in zip(BREAKS,BREAKS[1:]):
        selected.update(a+np.argsort(np.abs(offsets[a-FIRST:b-FIRST]))[:90])
    rows = []
    errors = []
    for x in sorted(map(int,selected)):
        n, m = x**4, int(roots[x-FIRST])
        L, correction = 4*arb(x).log(), arb(0)
        for e in range(2,n.bit_length()):
            r = int(fmpz(n).root(e))
            assert r**e <= n < (r+1)**e
            correction += arb(pi(r))/e
        score = float((arb(n).li()-correction-arb(2).log()-m*m)*L/(x*x))-phases[x-FIRST]
        if x in known:
            errors.append(abs(score-(known[x]-m*m)*float(L)/(x*x)))
        else:
            rows.append((x, m, score, score*(x*x)/float(L)))
    ordered = []
    for a,b in zip(BREAKS,BREAKS[1:]):
        ordered.extend(sorted((r for r in rows if a<=r[0]<b), key=lambda r: abs(r[2]))[:4])
    with (source/'wide-search-targets.csv').open() as stream:
        reference = list(csv.DictReader(stream))
    assert len(ordered) == len(reference) == 32
    for (x,m,score,difference), r in zip(ordered,reference):
        assert (x,m) == (int(r['x']),int(r['root']))
        assert abs(score-float(r['normalized_prediction'])) < 2e-8
        assert abs(difference-int(r['predicted_difference'])) < 2
    print(len(phases), 'inputs,', len(selected), 'refined,', len(errors), 'controls,',
          'median normalized error', median(errors), 'maximum', max(errors))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled to reproduce the checks.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zero-table', type=Path, required=True)
    parser.add_argument('--bands', type=Path, nargs=5, required=True)
    parser.add_argument('--center-library', type=Path, required=True)
    parser.add_argument('--primecount-library', type=Path, required=True)
    parser.add_argument('--source', type=Path, default=BASE)
    parser.add_argument('--threads', type=int, default=2)
    parser.add_argument('--group-size', type=int, default=3_200_000)
    args = parser.parse_args()
    if args.threads<1 or args.group_size<1:
        parser.error('threads and group size must be positive')
    heights = np.asarray(read_centers(args.zero_table),dtype=float)/LOW_SCALE
    logs = 4*np.log(np.arange(FIRST,LAST+1,dtype=float))
    low = sum_low(heights, logs, args.threads)
    phases = low+sum_high(args.bands, logs, args.threads, args.group_size)
    roots, offsets = rough_roots(args.center_library, phases)
    check_ranking(phases, roots, offsets, args.primecount_library, args.source)
