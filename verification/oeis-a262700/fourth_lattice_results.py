"""Reconcile the certified lattice windows, measured counts and higher-power exclusions."""
import argparse
import csv
import json
from math import isqrt
from pathlib import Path
import subprocess

from flint import ctx, fmpz

from fourth_lattice import count_window
from fourth_lattice_windows import required_psi_hundredths
from higher_root_powers import verify_remaining
from prime_power_bits import integer_root

DIR = Path(__file__).resolve().parent
ROOT_LIMIT = 10**19


def prime_base(n):
    trial = n>=2 and all(n%p for p in range(2,isqrt(n)+1))
    assert trial == bool(fmpz(n).is_prime())
    return trial


def summarize(cert, windows, directory, power_cert, binary=None, flag='--gourdon'):
    ctx.prec=224
    classes=cert['classes']
    squarefree_parts=[d for d in range(1,20) if all(d%(p*p) for p in range(2,isqrt(d)+1))]
    assert [c['d'] for c in classes]==squarefree_parts
    for c in classes:
        assert c['first']==27_723
        assert c['last']==({1:10**10,2:10**9}.get(c['d'],10**8))
    with windows.open(newline='') as stream:
        rows=[tuple(map(int,r.values())) for r in csv.DictReader(stream)]
    expected=sorted((x,c['d'],a) for c in cert['classes'] for x,a in c['pairs'])
    assert [r[:3] for r in rows]==expected==sorted(set(expected))
    older=json.loads((directory/'powerful-root-certificate.json').read_text())
    prior={x:(lo,hi) for x,_,lo,hi,_,_ in older['windows']}
    slopes=json.loads((directory/'slope-zero-certificate.json').read_text())
    for data, spans in zip(slopes['prime_squares'],slopes['result']['large_windows'],strict=True):
        x=data['x']
        earlier=prior.get(x,(0,x**4))
        low=max(earlier[0],*(r['prime_count'][0] for r in spans.values()))
        high=min(earlier[1],*(r['prime_count'][1] for r in spans.values()))
        assert low<=high
        prior[x]=(low,high)
    exact={int(k):n for k,n in cert['exact_counts'].items()}
    bits={int(k):b for k,b in cert['parities'].items()}
    xs={x for x,_,_ in expected}
    assert exact.keys()<=xs and bits.keys()<=xs
    assert all(v in (0,1) and (x not in exact or exact[x]%2==v) for x,v in bits.items())
    result={}
    possible=[]
    primes=[]
    for x,d,a,sl,sh,lo,hi,inside in rows:
        m=d*a*a
        assert sl<=sh and 0<lo<=hi and bool(inside)==(lo<=m*m<=hi)
        if x in exact:
            n=exact[x]
            assert lo<=n<=hi and isqrt(n)**2<n<(isqrt(n)+1)**2
        p0,p1=prior.get(x,(0,x**4))
        if x in exact:
            assert p0<=exact[x]<=p1
        stats=result.setdefault(str(d),dict(initial=0,signed=0,remaining=0))
        stats['initial']+=1
        stats['signed']+=inside
        if inside and p0<=m*m<=p1 and x not in exact and bits.get(x,m%2)==m%2:
            stats['remaining']+=1
            possible.append((x,d,a))
            if d==1 and m<=ROOT_LIMIT and prime_base(a):
                primes.append([x,a])
    assert count_window(10**10+1,True)[0]>ROOT_LIMIT**2
    assert power_cert['screen']['limit']>=ROOT_LIMIT
    verify_remaining(power_cert,directory,None,flag)
    terms=cert['prime_power_terms']
    assert len(terms)==ROOT_LIMIT.bit_length()-2
    for e,r,p in terms:
        assert 2<=e<ROOT_LIMIT.bit_length() and r==integer_root(ROOT_LIMIT,e)==int(fmpz(ROOT_LIMIT).root(e))
        assert 0<=p<=r and r**e<=ROOT_LIMIT<(r+1)**e
        if binary:
            assert int(subprocess.check_output([binary,str(r),flag,'--threads=1']))==p
    assert [e for e,_,_ in terms]==list(range(2,ROOT_LIMIT.bit_length()))
    normalized=[]
    for x,p in primes:
        ctx.prec=192
        limits=required_psi_hundredths(x,p**4,False)
        ctx.prec=224
        assert limits==required_psi_hundredths(x,p**4,True)
        assert len(limits)==2 and limits[0]<=limits[1] and (limits[1]<-700 or limits[0]>700)
        normalized.append([x,*limits])
    return dict(by_class=result,all_pairs=len(possible),required_psi_hundredths=normalized,
                bounded_fourth_powers=sum(d==1 and a*a<=ROOT_LIMIT for x,d,a in possible),
                composite_prime_powers=sum(p for e,r,p in terms),prime_square_candidates=primes)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,default=DIR)
    parser.add_argument('--primecount',type=Path)
    parser.add_argument('--algorithm',choices=['gourdon','deleglise-rivat'],default='gourdon')
    args=parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    cert=json.loads((args.directory/'fourth-lattice-certificate.json').read_text())
    powers=json.loads((args.directory/'higher-root-certificate.json').read_text())
    result=summarize(cert,args.directory/'fourth-lattice-windows.csv',args.directory,powers,
                     args.primecount,'--'+args.algorithm)
    assert result==cert['result']
    print(result)
