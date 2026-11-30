"""Refine finite fourth-power enclosures by the convergent difference of the two zero sums."""

import argparse
import csv
from math import factorial
from pathlib import Path

from flint import acb, arb, ctx, fmpz

from grid_zeros import integral
from power_window_counts import candidates, previous_counts
from prime_power_bits import integer_root
from prime_power_windows import CHEBYSHEV, DENOMINATOR, FIRST, LAST, make_small_pi, prime_count_library, segmented_counts, verify_primitive
from psi_targets import low_term
from ten_billion_input import reciprocal_square_bound

BASE=Path(__file__).resolve().parent
HEIGHT=2048
VERIFIED_HEIGHT=3*10**12


def scan(directory, library, bits):
    ctx.prec=bits
    verify_primitive()
    roots=candidates(directory/'power-window-candidates.csv')
    direct=library is None
    small=make_small_pi()
    pi2=segmented_counts(FIRST,LAST).__getitem__ if direct else prime_count_library(library)
    exact=previous_counts()
    with (directory/'power-window-exact.csv').open() as stream:
        for row in csv.DictReader(stream):
            x=int(row['x']);n=int(row['gourdon_9_1'])
            assert exact.setdefault(x,n)==n
    far=reciprocal_square_bound(arb(VERIFIED_HEIGHT),arb(28)/100)
    tail=reciprocal_square_bound(arb(HEIGHT),arb(28)/100)
    count=integral(arb(HEIGHT).zeta_nzeros())
    assert count==1561
    ordinates=None
    excluded=[]
    ambiguous=[]
    tighter=[]
    checked=0
    for x,m in roots.items():
        n=x**4
        q=arb(x*x)
        L=4*arb(x).log() if direct else arb(n).log()
        if direct:
            scaled=pi2(x)*(DENOMINATOR//2)
            for j in range(3,n.bit_length()):
                scaled+=small(integer_root(n,j))*(DENOMINATOR//j)
            C=arb(scaled)/DENOMINATOR
        else:
            C=arb(pi2(x))/2
            for j in range(3,n.bit_length()):
                C+=arb(small(int(fmpz(n).root(j))))/j
        main=(L.ei() if direct else arb(n).li())-C
        # Functional-equation symmetry gives (t+1)/2 in place of t^beta
        # for the positive weights 1/gamma^2 above the verified height.
        high=(n+1)*far/(2*q)
        constant=((2*arb.pi()).log()-arb(2).log()*L)/q
        tiny=1/(q*n*n)
        r=(arb(1)/20+high)/L
        K=(constant-r-tiny).union(constant+r)
        b0,b1=CHEBYSHEV[(n//10**16).bit_length()-1]
        lower,upper=-arb(b1)/100,-arb(b0)/100
        if x in exact:
            v=(exact[x]-main)*L/q-K
            assert not (v<lower or v>upper)
            checked+=1
        candidate=(m*m-main)*L/q
        w=candidate-K
        if w<lower or w>upper:
            excluded.append((x,m))
            continue
        if lower < w and w < upper:
            continue
        ambiguous.append(x)
        if ordinates is None:
            zs=acb.zeta_zeros(1,count)
            ordinates=[z.imag for z in zs]
            assert all(z.real.contains(arb(1)/2) for z in zs)
            assert all(g>14 for g in ordinates) and ordinates[-1]<HEIGHT
        order=6 if direct else 4
        signed=sum((low_term(g,acb(arb(1)/2,g),L,order,direct) for g in ordinates),arb(0))
        residue=(tail+high)/L+arb(factorial(order))/(20*14**(order-1)*L**order)
        K2=(constant+signed-residue-tiny).union(constant+signed+residue)
        assert K.overlaps(K2)
        test=candidate-K2
        if test<lower or test>upper:
            excluded.append((x,m));tighter.append(x)
    return excluded,ambiguous,tighter,checked


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled to verify the certificate.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path)
    parser.add_argument('--bits',type=int,default=192)
    parser.add_argument('--source',type=Path,default=BASE)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    excluded,ambiguous,tighter,checked=scan(args.source,args.library,args.bits)
    if args.output:
        with args.output.open('w',newline='') as stream:
            writer=csv.writer(stream,lineterminator='\n');writer.writerow(['x','root']);writer.writerows(excluded)
    else:
        with (args.source/'refined-power-exclusions.csv').open() as stream:
            assert excluded==[tuple(map(int,row.values())) for row in csv.DictReader(stream)]
    print(f'{len(excluded)} additional exclusions; {len(ambiguous)} boundary cases, {len(tighter)} decided by low zeros; {checked} overlaps with exact counts')
    print('Boundary inputs',ambiguous,'extra exclusions from signed terms',tighter)
