"""Find possible squares satisfying |q m - p x| <= 32 and 1 <= p <= 50,000."""
import argparse
import csv
from math import gcd, isqrt
from pathlib import Path

from flint import ctx
from audit import enclosure
from powerful_roots import block_intervals
from power_window_counts import candidates
from screen import count_bounds

DIR = Path(__file__).resolve().parent
LIMIT = 50_000
OFFSET = 32
FIRST = 26_281
TIGHT_END = 56_234
STOP = 11 * (LIMIT+1)
HEADER = ('p','q','x','m','difference')


def ceildiv(n, d):
    return -((-n)//d)


def by_input(directory):
    ctx.prec = 128
    strict = candidates(directory/'power-window-candidates.csv')
    rows = []
    for base in range(FIRST, STOP, 256):
        block = block_intervals(base, min(base+255, STOP-1))
        for h,(lower,upper) in enumerate(block):
            x = base+h
            mlo, mhi = isqrt(lower-1)+1, isqrt(upper)
            if x <= TIGHT_END:
                if x not in strict:
                    continue
                mlo = mhi = strict[x]
            point = None
            for q in range(1, (STOP-1)//x+1):
                p0 = max(1, ceildiv(q*mlo-OFFSET,x), (q*x)//11)
                p1 = min(LIMIT, (q*mhi+OFFSET)//x)
                for p in range(p0,p1+1):
                    if gcd(p,q) != 1:
                        continue
                    if point is None:
                        lo,hi = count_bounds(x)
                        point = (max(mlo,isqrt(lo-1)+1),min(mhi,isqrt(hi)))
                    bottom=max(point[0],ceildiv(p*x-OFFSET,q))
                    top=min(point[1],(p*x+OFFSET)//q)
                    for m in range(bottom,top+1):
                        rows.append((p,q,x,m,q*m-p*x))
    return sorted(rows)


def by_denominator(directory):
    ctx.prec = 192
    strict = candidates(directory/'power-window-candidates.csv')
    rows = []
    for q in range(1,(STOP-1)//FIRST+1):
        for x in range(FIRST,(STOP-1)//q+1):
            if x <= TIGHT_END:
                if x not in strict:
                    continue
                roots = (strict[x],)
            else:
                lo,hi = enclosure(x)
                roots = range(isqrt(lo-1)+1,isqrt(hi)+1)
            for m in roots:
                p = (q*m+x//2)//x
                rem = q*m-p*x
                if 1 <= p <= LIMIT and abs(rem)<=OFFSET and gcd(p,q)==1:
                    rows.append((p,q,x,m,rem))
    return sorted(rows)


def read(path):
    with path.open(newline='') as stream:
        return [tuple(map(int,r.values())) for r in csv.DictReader(stream)]


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent',action='store_true')
    parser.add_argument('--directory',type=Path,default=DIR)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    rows=(by_denominator if args.independent else by_input)(args.directory)
    assert rows==sorted(set(rows))
    for p,q,x,m,d in rows:
        assert q*x<11*(p+1) and q*m==p*x+d and abs(d)<=OFFSET
    if args.output:
        with args.output.open('w',newline='') as stream:
            writer=csv.writer(stream,lineterminator='\n')
            writer.writerow(HEADER)
            writer.writerows(rows)
    else:
        assert rows==read(args.directory/'affine-candidates.csv')
    print(len(rows),'candidate tuples at',len({r[2] for r in rows}),'inputs',flush=True)
