"""Verify the perfect powers allowed by two prime-count intervals at ten billion to the fourth."""
import argparse
import json
from math import gcd, prod
from pathlib import Path

from flint import arb, ctx, fmpz

from power_output_roots import count_interval
from prime_power_bits import integer_root
from prime_power_bits import LARGE_COUNTS
from prime_power_windows import verify_primitive
from psi_targets import correction, small_pi_table
from powerful_windows import radius, to_prime_count
from ten_billion_input import reciprocal_square_bound
from triangular_window import integer_bounds, roots

DIR=Path(__file__).resolve().parent
X=10**10
PUBLISHED_LOW=1097789134889*10**26
PUBLISHED_HIGH=1097789134908*10**26
FINITE_LOW=1097789134895*10**26
FINITE_HIGH=1097789134901*10**26
LOW=10977891348982830246*10**19
HIGH=10977891348982830320*10**19


def finite_window():
    """Use only the verified finite zero height, with no tabulation of individual ordinates."""
    verify_primitive()
    t=arb(X**4)
    q=arb(X**2)
    L=t.log()
    height=arb(3*10**12)
    c=arb(38)
    eps=c/height
    mass=eps*(-eps).exp()*t*c.bessel_i(1)/(2*c.sinh())
    assert mass>1 and eps<arb(1)/1000 and L>2/abs(eps.log())
    smooth=(2*eps).exp()*(L+eps)*(eps*t*c.bessel_i(1)/(c.sinh()*mass.log())
            +arb(201)/100*eps*q+(2*t*t).log().log()/2)
    # The two-sided reciprocal sum includes every ordinate up to the verified height.
    low=(q+1)*(height/(2*arb.pi())).log()**2/(2*arb.pi())
    far=arb(16)/100*(t+4)/c.sinh()*(arb(71)/100*(c*eps).sqrt()).exp()*(3*c).log()*height.log()
    rad=smooth+low+far+4
    k=reciprocal_square_bound(height,arb(28)/100)/2
    a=arb(10**6)
    A=arb(1)/20+(2+k)/a.sqrt()+1/(a*a.sqrt())
    D=145+((arb(13)/3)*A*q+(arb(26)/11)*k*t)/L**2
    # At most 132 higher-power terms, each no greater than the square root.
    assert (X**4).bit_length()-1==132
    return integer_bounds(L.ei()-rad/L-132*q-D, L.ei()+rad/L+D+arb(1)/2)


def verify(data,independent,directory):
    ctx.prec=224 if independent else 160
    finite=finite_window()
    assert FINITE_LOW<=finite[0]<=finite[1]<=FINITE_HIGH
    # Johnston, Theorem 4.1 and Table 2, checked directly at the stated zero height.
    t=arb(X**4)
    L=t.log()
    assert arb(116)/10**7*(t/L**3).sqrt() < 3*10**12
    error=10**5*t.sqrt()*L
    published=integer_bounds(L.ei()-error-2,L.ei()+error+2)
    assert PUBLISHED_LOW<=published[0]<=finite[0]<=finite[1]<=published[1]<=PUBLISHED_HIGH
    lower,upper=count_interval(X,independent)
    ordinary=integer_bounds(lower-2,upper+2)
    assert LOW<=ordinary[0]<=ordinary[1]<=HIGH
    take_root=integer_root if independent else lambda n,k:int(fmpz(n).root(k))
    for lo,hi,first in [(PUBLISHED_LOW,PUBLISHED_HIGH,4),(LOW,HIGH,3)]:
        for e in range(first,hi.bit_length()):
            b=take_root(hi,e)
            assert b**e<lo<=hi<(b+1)**e
        assert 2**hi.bit_length()>hi
    first,last=roots([LOW,HIGH])
    assert first==data['first_root'] and last==data['last_root']
    divisors=data['proper_divisors']
    assert len(divisors)==last-first+1
    for n,d in zip(range(first,last+1),divisors):
        assert 1<d<n and n%d==0
    # Pratt certificates prove the primality of the factors without a probable-prime test.
    certs=data['pratt']
    proved={2}
    for p in sorted(int(v) for v in certs):
        generator,factors=certs[str(p)]
        assert p>2 and all(q in proved and e>=1 for q,e in factors)
        assert len({q for q,e in factors})==len(factors) and prod(q**e for q,e in factors)==p-1
        assert 1<generator<p and pow(generator,p-1,p)==1
        assert all(gcd(pow(generator,(p-1)//q,p)-1,p)==1 for q,e in factors)
        proved.add(p)
    table=data['tight_root_factors']
    assert [r[0] for r in table]==list(range(10477543294581430770,10477543294581430796))
    sharp=json.loads((directory/'triangular-window.json').read_text())
    assert roots(sharp['224']['result']['prime_count'])==[table[0][0],table[-1][0]]
    ctx.prec=224 if independent else 192
    phase=sharp[str(ctx.prec)]
    source=json.loads((directory/'powerful-root-certificate.json').read_text())
    recip=arb(source['low']['reciprocal_numerator']+source['high']['extra_reciprocal_numerator'])/2**40
    signed=[arb(u+v) for u,v in zip(phase['low_sum'],phase['high_sum'])]
    signed[0]-=2*recip
    signed[1]+=2*recip
    corr=correction(X,small_pi_table(),LARGE_COUNTS,independent)
    r=radius(X,8,28_284_271_247_461_900_976,recip,192 if independent else 128,full_rh=True)
    interval=to_prime_count(X,signed,corr,r,full_rh=True)
    assert interval==data['logan'][str(ctx.prec)]
    assert roots(interval)==[table[0][0],table[-1][0]]
    for m,factors in table:
        assert all(p in proved and e>=1 for p,e in factors)
        assert len({p for p,e in factors})==len(factors) and prod(p**e for p,e in factors)==m
    bound=min(max(p for p,e in factors if e==1) for _,factors in table)
    assert bound==177887
    return finite,ordinary,bound


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--independent",action="store_true")
    p.add_argument("--directory",type=Path,default=DIR)
    p.add_argument("--certificate",type=Path,default=DIR/'ten-billion-powers.json')
    args=p.parse_args()
    if not __debug__:
        p.error("Verification requires assertions")
    finite,ordinary,bound=verify(json.loads(args.certificate.read_text()),args.independent,args.directory)
    print("Finite-height count interval",finite)
    print("Schoenfeld count interval",ordinary)
    print("Every square candidate is composite and its root has a prime factor of exponent one at least",bound)
