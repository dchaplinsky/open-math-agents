"""Tighten prime-count intervals by integrating the explicit formula once before taking absolute values."""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

from flint import arb, ctx

ANCHOR = 10**19
HEIGHT = 3_000_000_000_000
MAX_INPUT = 2169 * 10**22


@lru_cache(maxsize=1)
def check_first_ordinates():
    if arb(14).zeta_nzeros().unique_fmpz() != 0 or arb(15).zeta_nzeros().unique_fmpz() != 1:
        raise ArithmeticError('Unexpected zero counts at 14 or 15')


def error_terms(n_int, partition=2):
    if not ANCHOR <= n_int <= MAX_INPUT or partition < 2:
        raise ValueError('Input outside the certified prime-count range')
    check_first_ordinates()
    a = arb(ANCHOR)
    n = arb(n_int)
    H = arb(HEIGHT)
    # Bounds for both signs of each ordinate. At most one positive zero is below 15.
    all_reciprocals = arb(2)/14**2 + 2*(arb(15).log()+1)/(15*arb.pi())
    if not all_reciprocals < arb(1)/4:
        raise ArithmeticError('Reciprocal-square majorant failed')
    k = (H.log()+1)/(arb.pi()*H)
    def primitive_bound(t):
        return t*t.sqrt()/4 + k*t*t + (2+k)*t + 1
    def w(t):
        return 1/(t*t.log()**2)

    # Partial summation against w. The endpoint at a comes from the integration constant.
    psi_error = primitive_bound(n)*w(n) + primitive_bound(a)*w(a)
    pp_error = arb(0)
    # For all t in [a,n], sum_{j>=2} theta(t^(1/j)) <= factor*sqrt(t).
    pp_factor = 1+n.log()/(arb(2).log()*a.root(6))
    left = ANCHOR
    while left < n_int:
        right = min(n_int, (left*partition)//(partition-1))
        u, v = arb(left), arb(right)
        l = u.log()
        droot = 2*(v.sqrt()-u.sqrt())
        # -w'(t)=(1+2/log t)/(t^2 log^2 t).
        psi_error += (1+2/l)/l**2 * (droot/4 + k*(v-u)
            + (2+k)*(v/u).log() + (1/u-1/v))
        pp_error += pp_factor*droot/l**2
        left = right
    return psi_error, pp_error


def tighten(n, old_lo, old_hi, partition):
    old_integral = (arb(n).sqrt()-arb(ANCHOR).sqrt())/(4*arb.pi())
    psi_error, prime_powers = error_terms(n,partition)
    # Undo the old integral radius. One integer covers its historical rounding on either side.
    new_lo = arb(old_lo-1)+old_integral-psi_error-prime_powers
    new_hi = arb(old_hi+1)-old_integral+psi_error
    lo = max(old_lo, int(new_lo.lower().ceil().unique_fmpz()))
    hi = min(old_hi, int(new_hi.upper().floor().unique_fmpz()))
    if lo > hi:
        raise ArithmeticError('Disjoint certified intervals')
    return lo, hi


def refine(base, output, bits, partition):
    if bits < 96:
        raise ValueError('Use at least 96 bits')
    ctx.prec = bits
    cols = ('z','x','y','required','lower','upper','excluded')
    with base.open(newline='') as stream:
        inputs = list(csv.DictReader(stream))
    results = []
    for row in inputs:
        z,x,y,v,old_lo,old_hi = (int(row[c]) for c in cols[:-1])
        n = y**4
        lo, hi = tighten(n,old_lo,old_hi,partition)
        results.append((z,x,y,v,lo,hi,int(v<lo or hi<v)))
    with output.open('w',newline='') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow(cols)
        writer.writerows(results)
    print(f'{sum(r[-1] for r in results)} of {len(results)} excluded.')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--bits',type=int,default=160)
    parser.add_argument('--partition',type=int,default=4)
    args=parser.parse_args()
    refine(args.base,args.output,args.bits,args.partition)
