"""Enumerate quartic prime counts whose square root has a prescribed squarefree part."""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import time

from flint import arb, ctx

from audit import enclosure
from composite_output_roots import johnston_interval
from power_output_roots import count_interval
from power_window_counts import candidates
from screen import count_bounds

DIR = Path(__file__).resolve().parent
SCALE = 1 << 64
START = 27_723
MAX_INPUT = 10**10
LOCAL_END = 56_234


def ceildiv(n, d):
    return -((-n)//d)


def lower_int(value):
    return int(value.lower().floor().unique_fmpz())


def upper_int(value):
    return int(value.upper().ceil().unique_fmpz())


def constants():
    ell = arb(40)
    actual = ell.ei()*ell/ell.exp()
    assert 1+1/ell < actual < 1+1/ell+3/ell**2
    assert 4*arb(START).log()>40 and 4*arb(MAX_INPUT).log()<93
    assert arb(11)/10*80 < ell**(arb(5)/4)
    assert 93**7 < (32*90)**4
    assert arb(1001)/1000*arb(93)**2/(8*arb.pi()*START**2)<arb(1)/100
    assert 32*arb.pi()*(arb(99)/100)**(arb(3)/4)>90*arb(1001)/1000
    assert START**2*ell/(8*arb.pi())>2000


def at_endpoint(x, radical, independent):
    if independent:
        fourth = arb(x**4)
        ell = fourth.log()
        value = fourth.li()
        root = value.sqrt().sqrt()/radical
        slope = (x**3*root)/(ell*value)
    else:
        ell = 4*arb(x).log()
        value = ell.ei()
        unscaled = value.root(4)
        root = unscaled/radical
        slope = x**3/(ell*unscaled**3*radical)
    b = lower_int(root*SCALE)
    t = lower_int(slope*SCALE)
    assert root*SCALE < b+2 and slope*SCALE < t+2
    return b, t


def convergent(n, d, limit):
    """Last continued-fraction convergent with denominator at most limit."""
    u, v, p, q = 0, 1, 1, 0
    while d:
        k, r = divmod(n, d)
        next_p, next_q = u+k*p, v+k*q
        if next_q > limit:
            break
        u, v, p, q = p, q, next_p, next_q
        n, d = d, r
    return p, q


def strip_left(base, length, d_floor, radical):
    b, t = at_endpoint(base, radical, False)
    last = length-1
    error = ceildiv(32*SCALE, base*d_floor)
    taylor = ceildiv(last*last*SCALE, 160*base*d_floor)
    p, q = convergent(t, SCALE, length)
    assert gcd(p,q)==1 and 1<=q<=length
    slope_error = q*t - p*SCALE
    lo = ceildiv(q*(b-taylor-error) + min(0,slope_error)*last, SCALE)
    hi = (q*(b+2+error) + max(0,slope_error+2*q)*last)//SCALE
    inv = pow(p, -1, q) if q>1 else 0
    for level in range(lo, hi+1):
        for h in range((-level*inv)%q, length, q):
            a = (level+p*h)//q
            offset = a*SCALE - b - h*t
            if -taylor-error <= offset <= 2+2*h+error:
                yield base+h, a


def floor_sum(n, m, a, b):
    """Sum floor((a*i+b)/m) for 0 <= i < n, with arbitrary signed b."""
    s, b = divmod(b, m)
    answer = n*s
    while True:
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        answer += qa*((n*(n-1))//2) + qb*n
        total = a*n+b
        if total < m:
            return answer
        n, b = divmod(total,m)
        m, a = a, m


def strip_right(base, length, d_floor, radical):
    """Count lattice points by two Euclidean floor sums, then bisect by input."""
    last = length-1
    b, t = at_endpoint(base+last, radical, True)
    error = ceildiv(32*SCALE, base*d_floor)
    taylor = ceildiv(last*last*SCALE, 160*base*d_floor)
    # At x=base+h the displacement from the right tangent point is h-last.
    bottom = b-last*t-2*last-taylor-error
    top = b+2-last*t+error
    def visit(start, size):
        if size <= 12:
            for h in range(start, start+size):
                low = ceildiv(t*h+bottom, SCALE)
                high = (t*h+top)//SCALE
                for a in range(low,high+1):
                    yield base+h,a
            return
        count = (floor_sum(size,SCALE,t,t*start+top)
                 - floor_sum(size,SCALE,t,t*start+bottom-1))
        if count:
            half = size//2
            yield from visit(start, half)
            yield from visit(start+half, size-half)
    yield from visit(0,length)


def count_window(x, independent):
    if x**4 <= 2169*10**22:
        return enclosure(x) if independent else count_bounds(x)
    if x**4 <= 1101*10**23:
        low, high = johnston_interval(x, independent)
    else:
        low, high = count_interval(x, independent)
    # Keep two extra integers on either side of the logarithmic integral bounds.
    return int(low.lower().ceil().unique_fmpz())-2, int(high.upper().floor().unique_fmpz())+2


def squarefree(d):
    return all(d % (i*i) for i in range(2, isqrt(d)+1))


def width(x, d_floor, right):
    value = 80*x*d_floor
    k = int(round(value**(1/3)))
    while k**3 > value:
        k-=1
    while (k+1)**3 <= value:
        k+=1
    return max(1,k*3//2 if right else k)


def scan(first, last, d, method, directory):
    assert START <= first <= last <= MAX_INPUT and d>0 and squarefree(d)
    ctx.prec = 192 if method=='right' else 128
    constants()
    radical, d_floor = arb(d).sqrt(), isqrt(d)
    local = candidates(directory/'power-window-candidates.csv')
    removed = candidates(directory/'refined-power-exclusions.csv')
    pairs = []
    visited = blocks = 0
    base = first
    right = method=='right'
    while base<=last:
        length = min(width(base,d_floor,right), last-base+1)
        if method=='direct':
            def direct():
                for x in range(base,base+length):
                    low, high = count_window(x, True)
                    a0 = isqrt(isqrt((low-1)//(d*d)))+1
                    a1 = isqrt(isqrt(high//(d*d)))
                    for a in range(a0,a1+1):
                        yield x,a
            rough = direct()
        else:
            strip = strip_right if right else strip_left
            rough = strip(base,length,d_floor,radical)
        for x,a in rough:
            visited += 1
            if x<=LOCAL_END and (local.get(x)!=d*a*a or x in removed):
                continue
            n = (d*a*a)**2
            low,high = count_window(x, right or method=='direct')
            if low<=n<=high:
                pairs.append((x,a))
        base+=length
        blocks+=1
    pairs.sort()
    assert len(set(pairs))==len(pairs)
    return dict(first=first,last=last,d=d,pairs=pairs,blocks=blocks,strip_points=visited)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first',type=int,default=START)
    parser.add_argument('--last',type=int,default=MAX_INPUT)
    parser.add_argument('--d',type=int,default=1)
    parser.add_argument('--method',choices=('left','right','direct'),default='left')
    parser.add_argument('--directory',type=Path,default=DIR)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--verify',type=Path,help='recompute every listed squarefree class')
    args=parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    if args.verify:
        if args.method=='direct' or args.output:
            parser.error('The full certificate needs a tangent method and is read-only')
        cert=json.loads(args.verify.read_text())
        for case in cert['classes']:
            ends=case.get('right_ends',[case['last']]) if args.method=='right' else [case['last']]
            assert ends and ends[-1]==case['last'] and ends==sorted(set(ends))
            first=case['first']
            pairs=[]
            blocks=points=0
            for end in ends:
                result=scan(first,end,case['d'],args.method,args.directory)
                pairs.extend(map(list,result['pairs']))
                blocks+=result['blocks']
                points+=result['strip_points']
                first=end+1
            assert pairs==case['pairs'] and [blocks,points]==case[args.method]
        print(len(cert['classes']),'complete class enumerations verified')
        raise SystemExit(0)
    started=time.monotonic()
    record=scan(args.first,args.last,args.d,args.method,args.directory)
    if args.output:
        args.output.write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(args.method, args.d, args.first,args.last,record['blocks'],'blocks,',
          record['strip_points'],'strip points,',len(record['pairs']),'candidates,',
          round(time.monotonic()-started,2),'seconds', flush=True)
