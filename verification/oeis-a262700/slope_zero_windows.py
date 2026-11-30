"""Reproduce the prime-count intervals at the surviving reduced slopes and two prime-square roots."""

import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import subprocess

from flint import arb, ctx, fmpz

from certify_zeros import CUT
from grid_enclosures import WEIGHT_UNIT, extend_zero_sums, make_base
from grid_zeros import integral, upper
from integrated_bounds import tighten
from phase_brackets import HEIGHT, high_zero_sum
from prime_power_bits import integer_root
from prime_power_windows import verify_primitive
from reduced_slopes import BAND_END
from ten_billion_input import low_zero_sum
from triangular_window import integer_bounds, roots, triangle_radius
from zero_screen import interval_from_zero_sum

BASE = Path(__file__).resolve().parent


def weighted_correction(x, counts, independent):
    """J(x^4) - pi(x^4), using only prime counts at square and higher roots."""
    n = x**4
    correction = Fraction(0)
    for j in range(2, n.bit_length()):
        v = integer_root(n, j) if independent else int(fmpz(n).root(j))
        assert v**j <= n < (v+1)**j
        correction += Fraction(counts[v], j)
    return arb(correction.numerator)/correction.denominator


def count_window(x, signed, correction, bits):
    """Turn the Chebyshev zero sum into an interval for ordinary prime counting."""
    q = arb(x*x)
    log_t = 4*arb(x).log() if bits == 224 else arb(x**4).log()
    li_t = log_t.ei() if bits == 224 else arb(x**4).li()
    anchor = arb(10**6)
    # Under RH every zero contributes at most t^(3/2)/|rho*(rho+1)|
    # to the integrated formula. The two-sided reciprocal-square sum is < 1/20.
    coefficient = arb(1)/20+2/anchor.sqrt()+1/(anchor*anchor.sqrt())
    d_error = 145 + (arb(13)/3)*coefficient*q/log_t**2
    radius = None
    cells = 1024 if bits == 224 else 512
    for shift in range(4, 13):
        bound = triangle_radius(q, cells, mean_shift=shift, start_divisor=4)
        radius = bound if radius is None else radius.min(bound)
    return integer_bounds(li_t-correction+(-signed[1]-q*radius)/log_t-d_error,
                          li_t-correction+(-signed[0]+q*radius)/log_t+d_error)


def logan(row, reciprocals, cut):
    p, q, x, target, s0, s1 = row
    signed = arb(s0).union(arb(s1))
    lo, hi = interval_from_zero_sum(x, signed, reciprocals, cut, 64)
    return tighten(x**4, lo, hi, 7)


def read_slopes():
    with (BASE/'reduced-slope-candidates.csv').open(newline='') as stream:
        return [tuple(map(int, row.values())) for row in csv.DictReader(stream)]


def replay_phases(record, args):
    from tempfile import TemporaryDirectory
    from types import SimpleNamespace
    cases = [row[:4] for row in record['low']['rows']]
    with TemporaryDirectory() as temp:
        dest = Path(temp)/'base.json'
        inputs = Path(temp)/'input.json'
        inputs.write_text(json.dumps({'product_cases':cases}))
        make_base(SimpleNamespace(bits=160, bin_bits=16, shift=80,
            certificate=BASE/'zero-certificate.json', table=args.zero_table, screen=inputs, output=dest))
        assert json.loads(dest.read_text()) == record['low']
    ctx.prec = 160
    xs = {row[2] for row in record['high']['rows']}
    low = [row for row in record['low']['rows'] if row[2] in xs]
    certs = [folder/'certificate.json' for folder in args.bands]
    sums, extra, cut, brackets, total = extend_zero_sums(low, certs, args.library, 160, 15, args.workers)
    assert (cut, brackets, total) == (HEIGHT, 99_076_598, 101_373_302)
    assert upper(extra*WEIGHT_UNIT) == record['high']['extra_reciprocal_numerator']
    assert [row[:4]+[integral(s.lower().floor()), upper(s)] for row,s in sums] == record['high']['rows']
    for case in record['prime_squares']:
        x = case['x']
        for bits in (192, 224):
            ctx.prec = bits
            raw = case['phases'][str(bits)]
            s = low_zero_sum(args.zero_table, bits == 224, input_value=x)
            assert [integral(s.lower().floor()), upper(s)] == raw['low']
            assert high_zero_sum(args.bands, 16 if bits==224 else 15,
                       None if bits==224 else args.library, input_value=x) == raw['high']


def verify(record, slopes, check_result=True):
    counts = {int(v):p for v,p in record['small_prime_counts'].items()}
    assert len(counts) == len(record['small_prime_counts'])
    expected = {integer_root(case["x"]**4,j) for case in record["prime_squares"]
                for j in range(2,(case["x"]**4).bit_length())}
    assert counts.keys() == expected
    ctx.prec = 160
    verify_primitive()
    low, high = record['low'], record['high']
    assert (low['cut'], low['weight_unit'], low['bits'], low['bin_bits'], low['shift']) == (CUT, WEIGHT_UNIT, 160, 16, 80)
    assert [row[:4] for row in low['rows']] == [[p,q,x,m*m] for p,q,x,m in slopes if x>BAND_END]
    recip = arb(low['reciprocal_numerator'])/WEIGHT_UNIT
    result = {}
    keep = []
    for row in low['rows']:
        _,_,x,target,s0,s1 = row
        assert s0 <= s1
        lo,hi = logan(row, recip, CUT)
        if lo<=target<=hi:
            keep.append(row[:4])
        else:
            result[x] = 'low zeros'
    assert [row[:4] for row in high['rows']] == keep
    assert high['extra_unit']==WEIGHT_UNIT
    recip += arb(high['extra_reciprocal_numerator'])/WEIGHT_UNIT
    for row in high['rows']:
        _,_,x,target,s0,s1 = row
        assert s0 <= s1
        lo,hi = logan(row, recip, HEIGHT)
        if not lo<=target<=hi:
            result[x] = 'high zeros'
    outcomes = []
    for case in record['prime_squares']:
        x = case['x']
        info = {}
        for bits in (192,224):
            ctx.prec = bits
            raw = case['phases'][str(bits)]
            assert raw['low'][0] <= raw['low'][1] and raw['high'][0] <= raw['high'][1]
            signed = [arb(a+b) for a,b in zip(raw['low'],raw['high'])]
            interval = count_window(x,signed,weighted_correction(x,counts,bits==224),bits)
            info[str(bits)] = {'prime_count':interval,'roots':roots(interval)}
        outcomes.append(info)
    answer = {'analytic_exclusions':{str(k):v for k,v in sorted(result.items())},'large_windows':outcomes}
    if check_result:
        assert answer == record['result']
    return answer


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled to verify the certificate.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zero-table', type=Path)
    parser.add_argument('--bands', type=Path, nargs=5)
    parser.add_argument('--library', type=Path, default=BASE/'grid_signs.so')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--primecount', type=Path, help='recompute all smaller prime counts')
    parser.add_argument('--algorithm', choices=['gourdon','deleglise-rivat'], default='gourdon')
    args=parser.parse_args()
    record=json.loads((BASE/'slope-zero-certificate.json').read_text())
    if bool(args.zero_table) != bool(args.bands):
        parser.error('Raw zero replay requires both --zero-table and --bands')
    if args.zero_table:
        replay_phases(record,args)
    if args.primecount:
        for v,p in record['small_prime_counts'].items():
            actual=int(subprocess.check_output([args.primecount, v, '--'+args.algorithm, '--threads=1']))
            assert actual == p
    result=verify(record,read_slopes())
    print(f"{len(result['analytic_exclusions'])} reduced slopes excluded analytically")
    for case,info in zip(record['prime_squares'],result['large_windows']):
        print(f"x={case['x']:,}: candidate roots {info['224']['roots']}")
