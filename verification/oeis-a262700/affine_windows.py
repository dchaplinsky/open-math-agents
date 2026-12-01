"""Verify the finite affine-line exclusions and the large-slope example."""
import argparse
import json
from math import isqrt
from pathlib import Path
import subprocess

from flint import arb, ctx
from affine_inverse import GRID, center, check_constants, locate
from affine_roots import LIMIT, read
from powerful_windows import all_windows, replay_phases
from power_output_roots import count_interval
from triangular_window import roots

DIR = Path(__file__).resolve().parent
OFFSETS = (0,1,2,4,8,16,32)


def large_slope(directory):
    ctx.prec = 224
    check_constants()
    t = 10**10
    a = 2_095_508_659
    start = 9_000_000_000
    max_error = 840_000_000
    assert locate(a,2) == [t]
    ctx.prec = 224
    assert center(t*GRID+418) < arb(a)/2 < center(t*GRID+419)
    lower, upper = count_interval(start,True)
    assert 0<lower and (upper+2).sqrt()/start < 946_000_000
    assert 2*(a-2*10**8) > max_error
    assert (a-2*946_000_000)*10**8 > max_error
    assert max_error*(4*arb(start+1).log()).sqrt() < 2*(arb(45)/100)*start
    outcomes = json.loads((directory/'ten-billion-powers.json').read_text())
    low,high = outcomes['logan']['224']
    center_at_input = arb(a)*t/2
    assert arb(418_569_204_230_470)/10**6 < center_at_input-arb(high).sqrt()
    assert center_at_input-arb(low).sqrt() < arb(418_569_230_904_792)/10**6
    first,last = roots([low,high])
    assert [first,last] == [10_477_543_294_581_430_770,10_477_543_294_581_430_795]
    offsets = [2*m-a*t for m in range(first,last+1)]
    assert offsets == list(range(-837_138_460,-837_138_409,2))
    assert 2*max_error+1-len(offsets) == 1_679_999_975
    assert min(abs(d) for d in offsets)*(4*arb(t+1).log()).sqrt() > 2*(arb(2)/5)*t
    return offsets


def survivors(record, tuples, directory, primecount=None, parity_binary=None, second_primecount=None):
    counts = {int(k):v for k,v in record['exact_counts'].items()}
    parities = {int(k):v for k,v in record['parities'].items()}
    assert locate(5125,1)==[32634]
    assert counts[32634]==27_972_321_007_745_283 and counts[32634]%4==3
    windows = {x:(lo,hi) for x,_,lo,hi,_,_ in record['windows']}
    representatives = {}
    slope_inputs = {}
    for p,q,x,m,offset in tuples:
        representatives[x] = min(m,representatives.get(x,m))
        assert x == slope_inputs.setdefault((p,q),x)
    assert len(windows)==len(record['windows'])
    assert record['screen']['candidates']==[list(v) for v in sorted(representatives.items())]
    assert representatives.keys()==windows.keys()
    assert counts.keys()<=windows.keys() and parities.keys()<=windows.keys()
    rejected = {x:m for x,m in read(directory/'refined-power-exclusions.csv')}
    if primecount:
        def direct(t):
            return int(subprocess.check_output([primecount,str(t),'--gourdon','--threads=1']))
        for arg,n in record['small_prime_counts'].items():
            assert direct(int(arg))==n
    for x,n in counts.items():
        lo,hi=windows[x]
        assert lo<=n<=hi and isqrt(n)**2<n<(isqrt(n)+1)**2
        if primecount:
            assert direct(x**4)==n
    secondary = {int(k):v for k,v in record.get('independent_counts',{}).items()}
    assert secondary.keys()<=counts.keys()
    for x,n in secondary.items():
        assert counts[x]==n
        if second_primecount:
            assert int(subprocess.check_output([second_primecount,str(x**4),'--deleglise-rivat','--threads=1']))==n
    for x,b in parities.items():
        assert b in (0,1) and (x not in counts or b==counts[x]%2)
        if parity_binary:
            assert int(subprocess.check_output([parity_binary,str(x**4)]))==b
    analytic=[]
    result=[]
    for p,q,x,m,d in tuples:
        lo,hi = windows[x]
        if not lo<=m*m<=hi or rejected.get(x)==m:
            continue
        row=[p,q,x,m,d]
        analytic.append(row)
        if x not in counts and parities.get(x,m%2)==m%2:
            result.append(row)
    return analytic,result


def thresholds(rows):
    return {str(d): min((p for p,q,x,m,b in rows if abs(b)<=d),default=LIMIT+1)-1
            for d in OFFSETS}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate',type=Path,default=DIR/'affine-certificate.json')
    parser.add_argument('--directory',type=Path,default=DIR)
    parser.add_argument('--candidates',type=Path,default=DIR/'affine-candidates.csv')
    parser.add_argument('--independent',action='store_true')
    parser.add_argument('--zero-table',type=Path)
    parser.add_argument('--bands',type=Path,nargs=5)
    parser.add_argument('--library',type=Path)
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--primecount',type=Path)
    parser.add_argument('--parity-binary',type=Path)
    parser.add_argument('--second-primecount',type=Path)
    args=parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    if len({bool(args.zero_table),bool(args.bands),bool(args.library)})!=1:
        parser.error('A raw replay needs the zero table, five bands and the grid library')
    record=json.loads(args.certificate.read_text())
    tuples=read(args.candidates)
    if args.zero_table:
        replay_phases(record,args)
    assert all_windows(record,args.independent)==record['windows']
    analytic,remaining=survivors(record,tuples,args.directory,args.primecount,args.parity_binary,args.second_primecount)
    assert [len(analytic),remaining,thresholds(remaining)]==record['result']
    if args.independent:
        for p,q,x in {(p,q,x) for p,q,x,m,d in tuples}:
            assert locate(p,q)==[x]
    print('Signed-window survivors',len(analytic),'final rows',len(remaining),'distinct inputs',len({r[2] for r in remaining}))
    print('Numerators excluded by offset',thresholds(remaining))
    print('Only signed offsets at the ten-billion input',large_slope(args.directory)[::25])
