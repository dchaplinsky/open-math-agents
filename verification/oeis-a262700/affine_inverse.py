"""Recover the only possible quartic input for a supplied rational slope."""
import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path
import subprocess

from flint import arb, ctx

FIRST = 26_281
GRID = 1024
MARGIN = Fraction(493,1000)


def center(tick):
    """G(x) = sqrt(li(x^4))/x at the positive rational x = tick/1024."""
    x = arb(tick)/GRID
    return (4*x.log()).ei().sqrt()/x


def check_constants():
    ctx.prec = max(128, ctx.prec)
    x = arb(FIRST)
    v = 4*(x+1).log()
    assert 4*(x-1).log() > 40
    assert arb(40).ei() < arb(21)/20*arb(40).exp()/40
    assert arb(40).ei() > arb(40).exp()/40
    assert arb(19)/20/(arb(21)/20).sqrt() > arb(92)/100
    assert v*v/(8*arb.pi()*x)+2*v/x**3 < arb(3)/1000
    assert 1800*v.sqrt()/x < arb(45)/100
    assert Fraction(92,100)*MARGIN > Fraction(453,1000)
    assert 2*MARGIN+Fraction(4,GRID) < 1


def locate(p, q):
    """Return zero or one integers, rigorously including every possible input above the prefix."""
    if p < 1 or q < 1:
        raise ValueError('The numerator and denominator must be positive')
    ctx.prec = max(128, p.bit_length()-q.bit_length()+96)
    check_constants()
    r = arb(p)/q
    left = (FIRST-1)*GRID
    # Any eligible inverse is to the right of FIRST-1. A small slope may have none.
    right = 2*left
    while not center(right) > r:
        right *= 2
    while right-left > 4:
        gap = (right-left)//3
        a, b = left+gap, right-gap
        va, vb = center(a), center(b)
        if va > r:
            right = a
        elif vb < r:
            left = b
        elif va < r and vb > r:
            left, right = a, b
        elif va < r:
            left = a
        elif vb > r:
            right = b
        else:
            # At distinct interior points strict monotonicity separates at least one from r.
            ctx.prec *= 2
            r = arb(p)/q
    lower = Fraction(left,GRID)-MARGIN
    upper = Fraction(right,GRID)+MARGIN
    first = max(FIRST, -((-lower.numerator)//lower.denominator))
    last = upper.numerator//upper.denominator
    assert last-first < 1
    return list(range(first,last+1))


def measure(x, p, q, d, primecount):
    """Decide the specified affine band at its only possible input."""
    argument = str(x**4)
    def count(method):
        return int(subprocess.check_output([primecount,argument,method,'--threads=1']))
    n = count('--gourdon')
    m = isqrt(n)
    if m*m!=n:
        print('Excluded at every input. At the only candidate',x,'the prime count is',n)
        return
    assert count('--deleglise-rivat')==n
    offset=q*m-p*x
    print('Verified square at input',x,'with root',m,'and signed offset',offset)
    if abs(offset)>d:
        print('The specified band is excluded at every input.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p',type=int)
    parser.add_argument('q',type=int)
    parser.add_argument('--offset',type=int,default=0,help='Bound on the absolute value of q*m-p*x')
    parser.add_argument('--primecount',type=Path,help='Run an exact count at a recovered input')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Verification requires assertions')
    if args.p<1 or args.q<1 or not 0<=args.offset<=1800*args.q:
        parser.error('Use positive p,q and an absolute offset between 0 and 1800q')
    inputs=locate(args.p,args.q)
    print(inputs)
    if inputs and args.primecount:
        measure(inputs[0],args.p,args.q,args.offset,args.primecount)
