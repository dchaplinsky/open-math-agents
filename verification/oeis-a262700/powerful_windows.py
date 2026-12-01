"""Directed prime-count bounds using the Logan kernel and exact higher prime powers."""
import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from flint import arb, ctx

from grid_enclosures import WEIGHT_UNIT, extend_zero_sums, make_base
from grid_zeros import integral, upper
from prime_power_bits import integer_root
from prime_power_windows import verify_primitive
from slope_zero_windows import weighted_correction
from ten_billion_input import reciprocal_square_bound
from triangular_window import integer_bounds
from zero_screen import VERIFIED_HEIGHT, kernel, middle_sum, sinhc

DIR = Path(__file__).resolve().parent
CUT = 44_000_000


@lru_cache(maxsize=256)
def zero_tail(height, bits):
    assert bits == ctx.prec
    return reciprocal_square_bound(arb(height),arb(28)/100)


def radius(x, c_int, height, reciprocal, bins, full_rh=False):
    """Bound the half-weighted Chebyshev error about its signed low-zero sum."""
    q=arb(x*x)
    t=q*q
    L=t.log()
    c=arb(c_int)
    eps=c/height
    assert CUT < height and (full_rh or height <= VERIFIED_HEIGHT)
    assert c>=3 and eps<arb(1)/1000 and L>2/abs(eps.log())
    nu=c.bessel_i(1)/(2*c.sinh())
    mass=eps*(-eps).exp()*t*nu
    assert mass>1
    smooth=(2*eps).exp()*(L+eps)*(2*eps*t*nu/mass.log()
            +arb(201)/100*eps*q+(2*t*t).log().log()/2)
    middle=2*(q+1)*middle_sum(c,eps,CUT,height,bins)
    normalization=sinhc((c*c+(eps/2)**2).sqrt())/sinhc(c)
    weight=2*(q+1)*(1-kernel(c,eps,CUT)/normalization)*reciprocal
    factor=(arb(16)/100)*(arb(71)/100*(c*eps).sqrt()).exp()*(3*c).log()*arb(height).log()/c.sinh()
    far=(t+4)*factor
    line=3*(q+1)*factor/arb(2).sqrt()
    if full_rh:
        far=far.min(line)
    elif 2*height<=VERIFIED_HEIGHT:
        # Above twice the cutoff the complex Logan factor is <= 3 H/(|gamma| sinh c).
        beyond=3*height*(t+3)*zero_tail(VERIFIED_HEIGHT,ctx.prec)/(2*c.sinh())
        far=far.min(line+beyond)
    return smooth+middle+weight+far+4


def best_radius(x, reciprocal, bins, full_rh=False):
    q=x*x
    if full_rh:
        parameters=(3,4,5,6,8,10,12,16,24,32)
    else:
        center=int(arb(q).log().floor().unique_fmpz())
        parameters=sorted(set((8,14,20,26,32,38,center+4,center+6)))
    best=None
    best_mid=None
    best_pair=None
    for c in parameters:
        for width in (2,3,4,5,6,8,10,12):
            height=isqrt(c*q*q)//width
            heights=[height] if full_rh else {min(height,VERIFIED_HEIGHT),min(height,VERIFIED_HEIGHT//2)}
            for h in heights:
                if h<=CUT:
                    continue
                bound=radius(x,c,h,reciprocal,bins,full_rh)
                mid=float(bound.mid())
                if best_mid is None or mid<best_mid:
                    best_mid=mid
                    best_pair=(c,h)
                best=bound if best is None else best.min(bound)
    assert best_pair is not None
    return best,best_pair


def to_prime_count(x,signed,correction,rad,full_rh=False):
    q=arb(x*x)
    t=q*q
    L=t.log()
    a=arb(10**6)
    k=arb(0) if full_rh else zero_tail(VERIFIED_HEIGHT,ctx.prec)/2
    A=arb(1)/20+(2+k)/a.sqrt()+1/(a*a.sqrt())
    D=145+((arb(13)/3)*A*q+(arb(26)/11)*k*t)/L**2
    center=L.ei()-correction
    # Between half weight and full weight the endpoint can gain at most log(t)/2.
    return integer_bounds(center+(-signed[1]-rad)/L-D,center+(-signed[0]+rad)/L+D+arb(1)/2)


def all_windows(record, independent=False):
    ctx.prec=224 if independent else 160
    verify_primitive()
    low,high=record['low'],record['high']
    pairs=record['screen']['candidates']
    assert [r[:4] for r in low['rows']]==[[0,0,x,m*m] for x,m in pairs]
    assert [r[:4] for r in high['rows']]==[r[:4] for r in low['rows']]
    assert low['weight_unit']==WEIGHT_UNIT and low['cut']==1_132_491
    counts={int(k):v for k,v in record['small_prime_counts'].items()}
    needed={integer_root(x**4,e) for x,m in pairs for e in range(2,(x**4).bit_length())}
    assert counts.keys()==needed
    reciprocal=arb(low['reciprocal_numerator']+high['extra_reciprocal_numerator'])/WEIGHT_UNIT
    result=[]
    for (x,m),row in zip(pairs,high['rows']):
        s0,s1=map(arb,row[-2:])
        assert s0<=s1
        correction=weighted_correction(x,counts,independent)
        if independent:
            c,h=record['windows'][len(result)][4:]
            r=radius(x,c,h,reciprocal,96)
        else:
            r,(c,h)=best_radius(x,reciprocal,96)
        lo,hi=to_prime_count(x,(s0,s1),correction,r)
        result.append([x,m,lo,hi,c,h])
    return result


def replay_phases(record,args):
    with TemporaryDirectory() as name:
        folder=Path(name)
        path=folder/'inputs.json'
        path.write_text(json.dumps({'product_cases':[[0,0,x,m*m] for x,m in record['screen']['candidates']]}))
        target=folder/'base.json'
        make_base(SimpleNamespace(bits=160,bin_bits=16,shift=80,certificate=args.directory/'zero-certificate.json',
                 table=args.zero_table,screen=path,output=target))
        assert json.loads(target.read_text())==record['low']
    ctx.prec=160
    certs=[p/'certificate.json' for p in args.bands]
    sums,extra,cut,brackets,total=extend_zero_sums(record['low']['rows'],certs,args.library,160,15,args.workers)
    assert (cut,brackets,total)==(CUT,99_076_598,101_373_302)
    assert upper(extra*WEIGHT_UNIT)==record['high']['extra_reciprocal_numerator']
    assert [row[:4]+[integral(s.lower().floor()),upper(s)] for row,s in sums]==record['high']['rows']


def surviving(record,primecount=None,algorithm="gourdon",parity_binary=None):
    counts={int(k):n for k,n in record['exact_counts'].items()}
    parities={int(k):v for k,v in record['parities'].items()}
    rows={x:(m,lo,hi) for x,m,lo,hi,_,_ in record['windows']}
    assert len(rows)==len(record['windows'])==len({m for m,lo,hi in rows.values()})
    assert counts.keys()<=rows.keys() and parities.keys()<=rows.keys()
    if primecount:
        def direct(t):
            return int(subprocess.check_output([primecount,str(t),'--'+algorithm,'--threads=1']))
        for n,value in record['small_prime_counts'].items():
            assert direct(n)==value
    for x,n in counts.items():
        m,lo,hi=rows[x]
        assert lo<=n<=hi and isqrt(n)**2<n<(isqrt(n)+1)**2
        if primecount:
            assert direct(x**4)==n
    for x,b in parities.items():
        assert b in (0,1) and (x not in counts or b==counts[x]%2)
        if parity_binary:
            assert int(subprocess.check_output([parity_binary,str(x**4)]))==b
    return [[x,m] for x,(m,lo,hi) in rows.items()
            if lo<=m*m<=hi and x not in counts and parities.get(x,m%2)==m%2]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--certificate",type=Path,default=DIR/'powerful-root-certificate.json')
    p.add_argument("--independent",action="store_true")
    p.add_argument("--directory",type=Path,default=DIR)
    p.add_argument("--zero-table",type=Path)
    p.add_argument("--bands",type=Path,nargs=5)
    p.add_argument("--library",type=Path)
    p.add_argument("--workers",type=int,default=1)
    p.add_argument("--primecount",type=Path)
    p.add_argument("--algorithm",choices=("gourdon","deleglise-rivat"),default="gourdon")
    p.add_argument("--parity-binary",type=Path)
    args=p.parse_args()
    if not __debug__:
        p.error("Verification requires assertions")
    if len({bool(args.zero_table),bool(args.bands),bool(args.library)})!=1:
        p.error("The raw replay needs the zero table, five bracket directories and grid library")
    data=json.loads(args.certificate.read_text())
    if args.zero_table:
        replay_phases(data,args)
    rows=all_windows(data,args.independent)
    assert rows==data['windows']
    print(sum(not lo<=m*m<=hi for x,m,lo,hi,c,h in rows),"exclusions from the signed windows")
    remaining=surviving(data,args.primecount,args.algorithm,args.parity_binary)
    assert remaining==data['remaining']
    assert all(m<n for (_,m),(_,n) in zip(remaining,remaining[1:]))
    first_fourth=next((x,isqrt(m)) for x,m in remaining if isqrt(m)**2==m)
    assert first_fourth==(103_653,39_982)
    print(len(remaining),"remaining powerful roots, first pair",remaining[0])
