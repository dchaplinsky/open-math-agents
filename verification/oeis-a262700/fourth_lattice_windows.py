"""Verify signed zero sums and sharpen the candidate windows for a specified squarefree part."""
import argparse
import csv
import json
from pathlib import Path

from flint import arb, ctx

from certify_zeros import COUNT, CUT, RADIUS, SCALE, TABLE_DIGEST, read_centers
from fourth_lattice import lower_int, upper_int
from large_zero_screen import sine_table, weight_bounds
from triangular_window import integer_bounds, triangle_radius, zero_count_through

DIR = Path(__file__).resolve().parent
TURN = 1 << 64
BINS = 1 << 14
WEIGHT_UNIT = 1 << 33
TRIG_UNIT = 1 << 20
NORMAL_UNIT = 1 << 30


class LowZeros:
    def __init__(self, path, certificate, fast):
        proof = json.loads(certificate.read_text())
        assert proof == dict(compressed_sha256=TABLE_DIGEST, cutoff=CUT, exact_zero_count=COUNT,
                             disjoint_sign_changes=COUNT, ordinate_scale=SCALE, radius_in_units=RADIUS)
        assert zero_count_through(CUT) == COUNT
        self.centers = read_centers(path)
        self.weights, self.b1, self.b2 = weight_bounds(self.centers, WEIGHT_UNIT)
        self.sines = sine_table(BINS, TRIG_UNIT)
        self.fast = fast
        assert upper_int(self.b1) * WEIGHT_UNIT * TRIG_UNIT < (1 << 63)
        if fast:
            import numpy as np
            self.np = np
            self.q = np.frombuffer(self.centers, dtype=np.uint64)
            self.w = np.frombuffer(self.weights, dtype=np.int64)
            self.t = np.frombuffer(self.sines, dtype=np.int64)

    def moment(self, slope, pure):
        shift = 64 - (BINS.bit_length()-1)
        if pure:
            return sum(w*self.sines[((k*slope) % TURN) >> shift]
                       for k,w in zip(self.centers,self.weights))
        idx = (self.q*self.np.uint64(slope)) >> self.np.uint64(shift)
        return int(self.np.dot(self.w, self.t[idx]))

    def bounds(self, x, cross_check=False):
        ell = arb(x**4).log()
        tau = 2*arb.pi()
        coeff = TURN*ell/(SCALE*tau)
        slope = lower_int(coeff)
        assert slope <= coeff < slope+1 and 0 <= slope < TURN
        total = self.moment(slope, not self.fast)
        if cross_check and self.fast:
            assert self.moment(slope, True) == total
        radius = arb(RADIUS)/SCALE
        angle_error = ell*radius + tau*(arb(self.centers[-1])/TURN + arb(1)/BINS)
        error = 2*(self.b1*(angle_error+arb(2)/TRIG_UNIT)
                   + arb(COUNT)/WEIGHT_UNIT + radius*self.b2) + self.b2
        middle = arb(2*total)/(WEIGHT_UNIT*TRIG_UNIT)
        return lower_int((middle-error)*NORMAL_UNIT), upper_int((middle+error)*NORMAL_UNIT)


def psi_conversion(x, independent):
    """Return the scale, main term, prime-power correction interval and integral error."""
    assert 27723 <= x <= 10**10
    q, n = arb(x*x), x**4
    t = arb(n)
    ell = t.log() if independent else 4*arb(x).log()
    li = t.li() if independent else ell.ei()
    lq = q.log()
    prime_error = q.sqrt()*lq/(8*arb.pi()) + 2
    prime_center = lq.ei() if independent else q.li()
    corr_low = (prime_center-prime_error)/2
    corr_high = ((prime_center+prime_error)/2 + t.root(3)/3 + arb(x)/4
                 + (n.bit_length()-5)*t.root(5)/5)
    anchor = arb(10**6)
    coeff = arb(1)/20 + 2/anchor.sqrt() + 1/(anchor*anchor.sqrt())
    d_error = 145 + (arb(13)/3)*coeff*q/ell**2
    assert corr_low > 0
    return q, ell, li, corr_low, corr_high, d_error


def required_psi_hundredths(x, count, independent):
    """Enclose (psi(x^4)-x^4)/x^2 if pi(x^4) is the supplied count."""
    q, ell, li, corr_low, corr_high, d_error = psi_conversion(x, independent)
    low = 100*ell*(count+corr_low-li-d_error)/q
    high = 100*ell*(count+corr_high-li+d_error)/q
    return [lower_int(low), upper_int(high)]


def prime_count_bounds(x, signed, independent):
    """Bounds from a triangular average and the Chebyshev bound of Lee and Nosal."""
    q, ell, li, corr_low, corr_high, d_error = psi_conversion(x, independent)
    r = ell*(ell-ell.log())/(8*arb.pi())
    lo, hi = -r, r
    for c in (6, 9, 12):
        rad = triangle_radius(q, 256, mean_shift=c, start_divisor=4, cutoff=CUT)
        lo = lo.max(-arb(signed[1])/NORMAL_UNIT-rad)
        hi = hi.min(-arb(signed[0])/NORMAL_UNIT+rad)
    assert lo < hi
    return integer_bounds(li-corr_high+q*lo/ell-d_error, li-corr_low+q*hi/ell+d_error)


def collect(files):
    rows = set()
    for path in files:
        rec = json.loads(path.read_text())
        for case in rec.get('classes', [rec]):
            rows.update((x,case['d'],a) for x,a in case['pairs'])
    return sorted(rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zero-table', type=Path)
    parser.add_argument('--directory', type=Path, default=DIR)
    parser.add_argument('--pure', action='store_true', help='use Python integers for every signed sum')
    parser.add_argument('--independent', action='store_true')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--verify', action='store_true', help='compare every recorded row without writing')
    parser.add_argument('--inputs', type=Path, nargs='+', required=True)
    args = parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    ctx.prec = 224 if args.independent else 192
    pairs = collect(args.inputs)
    old, original = {}, []
    if args.output.exists():
        with args.output.open(newline='') as stream:
            for r in csv.DictReader(stream):
                row = tuple(map(int,r.values()))
                old[row[0]] = row[3:5]
                original.append(row)
    zeros = LowZeros(args.zero_table,args.directory/'zero-certificate.json',not args.pure) if args.zero_table else None
    computed = {}
    results = []
    for x,d,a in pairs:
        if x not in computed:
            if zeros:
                signed = zeros.bounds(x, cross_check=len(computed)%50==0)
                if x in old:
                    assert signed == old[x]
            else:
                signed = old[x]
            computed[x] = signed
        signed = computed[x]
        lo, hi = prime_count_bounds(x, signed, args.independent)
        results.append((x,d,a,*signed,lo,hi,int(lo <= d*d*a**4 <= hi)))
    if args.verify:
        assert results == original, 'The signed windows do not reproduce'
    else:
        dest = args.output.with_suffix('.tmp')
        with dest.open('w',newline='') as stream:
            writer=csv.writer(stream,lineterminator='\n')
            writer.writerow(('x','d','a','signed_lo','signed_hi','count_lo','count_hi','in_window'))
            writer.writerows(results)
        dest.replace(args.output)
    print(len(results),'candidate pairs,',sum(r[-1] for r in results),'survive the signed window')
