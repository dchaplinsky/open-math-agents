"""Certify disjoint Hardy Z sign changes beyond the Odlyzko table on a dyadic grid."""
import argparse
from array import array
from concurrent.futures import ProcessPoolExecutor
import ctypes as C
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import monotonic

from flint import acb, arb, ctx

SCALE, BINS = 2**14, 2**14
COS_SCALE, WEIGHT_SCALE = 2**22, 2**25
TURN, RAW = 2**64, 2**54
CUT = 1_132_491
CHUNK = 32768


def integral(value):
    n = value.unique_fmpz()
    if n is None:
        raise ArithmeticError('Cannot certify integer')
    return int(n)


def approx(value):
    n = integral(value.lower().floor())
    if not abs(value-n) < 2:
        raise ArithmeticError('Fixed-point error exceeds two units')
    return n


def upper(value):
    return integral(value.upper().ceil())


@lru_cache(maxsize=20)
def theta_units(twice_t):
    t = arb(twice_t)/2
    theta = acb(arb(1)/4,t/2).lgamma().imag - (t/2)*LOG_PI
    return theta*TURN/TAU


def initialize(library, end, radius, samples, width, bits):
    global LIB, TAU, LOG_PI, LOGS, WEIGHTS, COSINES, COMMON, RADIUS, SAMPLES, WIDTH
    ctx.prec = bits
    TAU, LOG_PI = 2*arb.pi(), arb.pi().log()
    RADIUS, SAMPLES, WIDTH = radius,samples,width
    limit = upper((arb(end)/TAU).sqrt())
    if not 1 <= width <= 32 or not 1 <= end <= 125_000_000 or width*samples > 512:
        raise ValueError('Unsupported grid configuration')
    logs = [approx(TURN*arb(j).log()/(SCALE*TAU)) for j in range(1,limit+1)]
    ws = [approx(WEIGHT_SCALE/arb(j).sqrt()) for j in range(1,limit+1)]
    cs = [approx((arb(2*k)/BINS).cos_pi()*COS_SCALE) for k in range(BINS+1)]
    LOGS = (C.c_uint64*limit)(*logs)
    WEIGHTS = (C.c_int32*limit)(*ws)
    COSINES = (C.c_int32*(BINS+1))(*cs)
    # A quadratic interpolates theta at both ends and the midpoint.
    # The trigamma series gives |theta'''(t)| <= 1/t^2 + 2/t^3 < 2/t^2.
    steps = width*SCALE
    phase = arb(width)**3/(3*CUT**2) + TAU*(2*(1+steps+steps**2+end*SCALE))/TURN
    trig_err = phase + TAU/(BINS*256) + (TAU/BINS)**2/8 + arb(2)/COS_SCALE
    amplitude = 2*arb(limit).sqrt()
    rounding = 2*amplitude*trig_err + arb(4)*limit*(1+arb(2)/COS_SCALE)/WEIGHT_SCALE
    COMMON = rounding + (arb(127)/1000)/arb(CUT).root(4)**3
    # Prove every signed summation fits, including any intermediate partial sum.
    if sum(map(abs,ws))*256*max(map(abs,cs)) + 2*RAW >= 2**63:
        raise ArithmeticError('Accumulator could overflow')
    LIB = C.CDLL(str(library.resolve()))
    LIB.locate.restype = C.c_int
    LIB.locate.argtypes = [C.c_uint64,C.c_int,C.c_int,C.c_int,C.c_int,
        C.c_uint64,C.c_uint64,C.c_uint64,C.c_int64,C.c_int64,
        C.POINTER(C.c_uint64),C.POINTER(C.c_int32),C.POINTER(C.c_int32),C.POINTER(C.c_uint64)]


def local_data(left,width):
    right = left+width
    alpha = ((arb(left).union(arb(right)))/TAU).sqrt()
    integer = alpha.floor().unique_fmpz()
    if integer is None:
        return None
    n=int(integer)
    p=alpha-n
    v=p.min(1-p)
    # A sinc quotient removes both apparent singularities of the first correction.
    u=v-arb(1)/4
    b=v-arb(3)/4
    corr=(-b)*(2*u*b).sinc_pi()/(2*u).sinc_pi()/alpha.sqrt()
    if n % 2 == 0:
        corr=-corr
    if not abs(corr)<1:
        return None
    center=approx((corr*RAW).mid())
    error=upper(abs(corr*RAW-center) + RAW*COMMON)+1
    if abs(center)+error >= 2*RAW:
        raise ArithmeticError('Correction outside accumulator range')
    begin,mid,finish=theta_units(2*left),theta_units(left+right),theta_units(2*right)
    m=width*SCALE
    delta1,delta2=mid-begin,finish-begin
    co=[approx(u) % TURN for u in (begin,(4*delta1-delta2)/m,(2*delta2-4*delta1)/m**2)]
    return n,*co,center,error


def scan(task):
    start,stop,output=task
    hits=array('Q')
    buf=(C.c_uint64*(WIDTH*SAMPLES+1))()
    for left in range(start,stop,WIDTH):
        width=min(WIDTH,stop-left)
        inp=local_data(left,width)
        if inp is None:
            continue
        n,*coeff=inp
        k=LIB.locate(left*SCALE,width,SAMPLES,RADIUS,n,*coeff,LOGS,WEIGHTS,COSINES,buf)
        if k<0:
            raise ArithmeticError('Grid scanner rejected its parameters')
        hits.extend(buf[:k])
    if any(v-u<=2*RADIUS for u,v in zip(hits,hits[1:])):
        raise ArithmeticError('Overlapping brackets')
    if hits and not (start*SCALE<hits[0]-RADIUS and hits[-1]+RADIUS<stop*SCALE):
        raise ArithmeticError('Bracket outside its certified segment')
    # Direct FLINT checks are independent of the fixed-point sign implementation.
    checks=0
    for idx in sorted({k*(len(hits)-1)//8 for k in range(9)}) if hits else []:
        q=hits[idx]
        signs=[]
        for endpoint in (q-RADIUS,q+RADIUS):
            t=arb(endpoint)/SCALE
            phase=acb(arb(1)/4,t/2).lgamma().imag-(t/2)*LOG_PI
            s,c=phase.sin_cos()
            zeta=acb(arb(1)/2,t).zeta()
            v=c*zeta.real-s*zeta.imag
            signs.append(1 if v>0 else -1 if v<0 else 0)
        if signs[0]*signs[1]!=-1:
            raise ArithmeticError(f'Direct sign test disagrees at {q}/{SCALE}')
        checks+=1
    total=integral(arb(stop).zeta_nzeros())-integral(arb(start).zeta_nzeros())
    if total < len(hits):
        raise ArithmeticError('More disjoint sign changes than zeros')
    if hits.itemsize!=8:
        raise ValueError('Need 64-bit array entries')
    if sys.byteorder!='little':
        hits.byteswap()
    raw=hits.tobytes()
    name=f'zeros-{start}-{stop}.bin'
    (output/name).write_bytes(raw)
    return dict(start=start,stop=stop,total=total,brackets=len(raw)//8,direct_checks=checks,
                file=name,sha256=sha256(raw).hexdigest())


def run(args):
    if not CUT<=args.start<args.stop or args.workers<1 or args.bits<96 or args.samples not in (4,8,16) or not 0<args.radius<SCALE//args.samples:
        raise ValueError('Invalid zero scan')
    height=args.bound_height or args.stop
    if not args.stop<=height<=125_000_000:
        raise ValueError('The common error bound must cover the entire segment')
    args.output.mkdir(exist_ok=True,parents=True)
    tasks=[(a,min(a+CHUNK,args.stop),args.output) for a in range(args.start,args.stop,CHUNK)]
    args.library=args.library.resolve()
    start=monotonic()
    with ProcessPoolExecutor(args.workers,initializer=initialize,
            initargs=(args.library,height,args.radius,args.samples,args.width,args.bits)) as pool:
        records=[]
        for row in pool.map(scan,tasks):
            records.append(row)
            if len(records)%20==0 or len(records)==len(tasks):
                print(f"Through {row['stop']:,} after {monotonic()-start:.1f}s",flush=True)
    cert=dict(start=args.start,stop=args.stop,radius=args.radius,scale=SCALE,
              samples=args.samples,width=args.width,bits=args.bits,segments=records)
    if height!=args.stop:
        cert['bound_height']=height
    (args.output/'certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
    got=sum(v['brackets'] for v in records); total=sum(v['total'] for v in records)
    print(f'{got:,} disjoint sign changes among {total:,} zeros.',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--start',type=int,default=CUT)
    p.add_argument('--stop',type=int,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--library',type=Path,default=Path(__file__).with_name('grid_signs.so'))
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--samples',type=int,default=8)
    p.add_argument('--bound-height',type=int,help='Use one common error bound across a split scan.')
    p.add_argument('--radius',type=int,default=24)
    p.add_argument('--width',type=int,default=16)
    p.add_argument('--bits',type=int,default=128)
    run(p.parse_args())
