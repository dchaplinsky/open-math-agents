"""Exhaust all output roots m=a^e with e>=3 through eleven quintillion."""
import argparse
from functools import lru_cache
import json
from math import exp, isqrt, log
from pathlib import Path
import subprocess

from flint import arb, ctx, fmpz

from fourth_lattice import START, ceildiv, count_window, lower_int, upper_int
from power_output_roots import count_interval

DIR = Path(__file__).resolve().parent
OLDEST_ROOT = 121_682_666
LIMIT = 11 * 10**18
UNIT = 1 << 96


@lru_cache(maxsize=256)
def polynomial(base, width, right):
    p = base+width if right else base
    u = arb(p).log()
    v = 1/u
    main = arb(p**4).li() if right else (4*u).ei()
    coeff = [main, p**3*v, p*p*(3*v-v*v)/2, p*(6*v-5*v**2+2*v**3)/6,
             (6*v-11*v**2+12*v**3-6*v**4)/24]
    scaled = [lower_int(c*UNIT) for c in coeff]
    assert 10<u and all(k<=c*UNIT<k+2 for k,c in zip(scaled,coeff))
    rounded = ceildiv(2*sum(width**j for j in range(5)), UNIT)
    remainder = ceildiv(width**5,120*base)
    end = base+width
    error = upper_int(end**2*arb(end**4).log()/(8*arb.pi()))+rounded+remainder+4
    return p, scaled, error


def rough(x, right):
    width = 1 << max(0,x.bit_length()-(12 if right else 11))
    base = x//width*width
    p, (c0,c1,c2,c3,c4), err = polynomial(base,width,right)
    h = x-p
    center = ((((c4*h+c3)*h+c2)*h+c1)*h+c0)//UNIT
    return center-err, center+err


def guesses(first, stop, exponent, vector):
    if vector:
        import numpy as np
        logarithm, exponential = np.log, np.exp
    else:
        logarithm, exponential = log, exp
    def propose(b):
        target = (2*exponent)*logarithm(b)
        v = target+logarithm(target)
        for _ in range(3):
            series=1
            for k in range(10,0,-1):
                series=1+k*series/v
            v -= (v-logarithm(v)+logarithm(series)-target)/(1-1/v)
        return exponential(v/4)
    if vector:
        for i in range(first,stop,8192):
            bs=np.arange(i,min(i+8192,stop),dtype=np.float64)
            yield from map(int,propose(bs))
    else:
        for b in range(first,stop):
            yield int(propose(b))


def scan(right, vector):
    ctx.prec = 384 if right else 320
    assert count_interval(10**10,right)[1] < LIMIT**2
    exponents = [e for e in range(3,LIMIT.bit_length()) if e==4 or fmpz(e).is_prime()]
    records=[]
    all_pairs=set()
    for e in exponents:
        first = int(fmpz(OLDEST_ROOT).root(e))+1
        stop = int(fmpz(LIMIT).root(e))+1
        assert (first-1)**e<=OLDEST_ROOT<first**e and (stop-1)**e<=LIMIT<stop**e
        possible=[]
        for b,u in zip(range(first,stop),guesses(first,stop,e,vector),strict=True):
            target=b**(2*e)
            if rough(u,right)[1] < target < rough(u+1,right)[0]:
                continue
            if not (rough(u-1,right)[1]<target<rough(u+2,right)[0]):
                raise ArithmeticError(f'Proposed neighbors failed certification at base {b}, exponent {e}')
            for x in (u,u+1):
                if x < START:
                    continue
                lo,hi=count_window(x,right)
                if lo<=target<=hi:
                    possible.append([x,b])
                    all_pairs.add((x,b**e))
        records.append(dict(e=e,first=first,last=stop-1,checked=stop-first,candidates=possible))
    return dict(previous_root=OLDEST_ROOT,limit=LIMIT,exponents=records,pairs=sorted(map(list,all_pairs)))


def verify_remaining(certificate, directory, binary, flag):
    evidence=json.loads((directory/'powerful-root-certificate.json').read_text())
    windows={(x,m):(lo,hi) for x,m,lo,hi,_,_ in evidence['windows']}
    exact=certificate['counts']
    assert set(exact)=={str(x) for x,m in certificate['screen']['pairs']}
    for x,m in certificate['screen']['pairs']:
        n=exact[str(x)]
        lower,upper=windows[x,m]
        assert lower<=n<=upper and not lower<=m*m<=upper
        assert isqrt(n)**2<n<(isqrt(n)+1)**2
        if binary:
            calculated=subprocess.check_output([binary,str(x**4),flag,'--threads=2'])
            assert int(calculated)==n


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent',action='store_true')
    parser.add_argument('--numpy',action='store_true',help='vectorize guesses; every bracket is checked in integer arithmetic')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--verify',type=Path)
    parser.add_argument('--directory',type=Path,default=DIR)
    parser.add_argument('--primecount',type=Path,help='recompute the two surviving prime counts')
    parser.add_argument('--algorithm',choices=['gourdon','deleglise-rivat'],default='gourdon')
    args=parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    result=scan(args.independent,args.numpy)
    if args.verify:
        certificate=json.loads(args.verify.read_text())
        assert result==certificate['screen']
        verify_remaining(certificate,args.directory,args.primecount,'--'+args.algorithm)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(sum(e['checked'] for e in result['exponents']),'base/exponent pairs,',len(result['pairs']),'candidates',result['pairs'])
