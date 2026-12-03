"""Verify the Chebyshev bound at x=400312915 using signed zeros and a shifted average."""
import argparse
from array import array
import ctypes
import hashlib
import json
from functools import lru_cache
from pathlib import Path
import sys

from flint import arb,ctx
from fourth_lattice import lower_int,upper_int
from fourth_lattice_windows import required_psi_hundredths
from grid_zeros import integral,SCALE,TURN,upper
from phase_brackets import TRIG,UNIT,c_sums,high_zero_sum,python_sums
from ten_billion_input import low_zero_sum,reciprocal_square_bound
from triangular_window import zero_count_through

BASE=Path(__file__).resolve().parent
X=400_312_915
PRIME=134_608_679
START=44_000_000
HEIGHT_LIMIT=125_000_000
CHUNK=32_768
TICKS=16
NORM=2**40


@lru_cache(maxsize=24)
def negative_side(x, cnum, theta1000, cells, bits):
    assert ctx.prec==bits
    q=arb(x*x)
    t=q*q
    ell=t.log()
    h=arb(cnum)/(100*q)
    theta=arb(theta1000)/1000
    b=1-theta
    area=arb(0)
    for i in range(cells):
        l=b*i/cells
        r=b*(i+1)/cells
        length=t*h*r
        assert length>1 and length<t
        mass=(r-l)*(b-(r+l)/2)
        area+=mass*2*length/length.log()
    # Higher powers in the short interval. Sum 1/j^2 < 1 over j >= 2.
    jmax=(x**4).bit_length()
    return (ell*area+ell*(q*h+1+arb(jmax).log()))/q


@lru_cache(maxsize=4)
def quadrature_coefficients(bits,cells):
    """Integrate sinc(z/2)^2 minus the unit baseline, using upper bounds on each cell."""
    assert bits==ctx.prec and cells%32==0
    slope=offset=arb(0)
    for i in range(cells//32,128*cells):
        a,b=arb(i)/cells,arb(i+1)/cells
        m=(a+b)/2
        value=(m/2).sinc()**2
        derivative=(arb(1)/3).min(2/a**2+8/a**3)
        excess=arb(1).min(value+derivative/(2*cells))-int(i<cells)
        weight=(b/a).log()*excess
        slope+=weight
        offset+=weight*(a*b).log()/2
    return slope,offset


def normalized_radius(x,V,cnum,theta1000,cells,quadrature):
    q=arb(x*x)
    c=arb(cnum)/100
    h=c/q
    H=1/h
    theta=arb(theta1000)/1000
    assert 0<theta<1 and 44_000_000<=V<=125_000_000 and 0<h<arb(1)/100
    v=arb(V)
    tau=2*arb.pi()
    logH=(H/tau).log()
    logV=(v/tau).log()
    small=v/H
    assert 0<small<arb(1)/32 and logV>0
    A=arb(3)/2-arb.const_euler()
    B=(A*A+arb(5)/4-arb.pi()**2/12)/2
    if quadrature:
        slope,offset=quadrature_coefficients(ctx.prec,512)
        end=arb(128)
        tail_integral=2*((H*end/tau).log()+arb(1)/2)/end**2
        integral=((logH**2-logV**2)/2+slope*logH+offset+tail_integral)/arb.pi()
    else:
        integral=((logH**2-logV**2)/2+A*logH+B+small**2*(logV/24+arb(1)/48))/arb.pi()
    # |z F'(z)| <= 4 and 0 <= F <= 1.
    variation=2*arb(28)/100*(6*v.log()+5)/v
    # The imaginary part of the argument of the sine contributes <= 1/gamma^2.
    assert 4*(h/4).sinh()**2<h*h
    tail=(h*theta/2).exp()*(integral+variation+reciprocal_square_bound(v,arb(28)/100)/v)
    # |exp(rho u)-1|/|rho| <= |u| exp(|u|/2) for the known low zeros.
    low=2*zero_count_through(V)*2*h*h.exp()
    main=theta*c+2*q*h**2*(2*h).exp()
    return main+negative_side(x,cnum,theta1000,cells,ctx.prec)+low+tail+3/q


def phase_tables(bits, compiled):
    """Bound each phase using the grid radius, slope rounding and bin half width."""
    tau=2*arb.pi()
    ell=arb(X**4).log()
    slope=integral((TURN*ell/(SCALE*tau)).floor())
    count=2**bits
    angle=ell*TICKS/SCALE+tau*(arb(HEIGHT_LIMIT*SCALE)/TURN+arb(1)/(2*count))
    tables=[[],[]]
    for j in range(count):
        midpoint=(arb(j)+arb(1)/2)*tau/count
        value=arb(midpoint,angle).sin()*TRIG
        tables[0].append(integral(value.lower().floor()))
        tables[1].append(upper(value))
    if compiled:
        tables=[(ctypes.c_int32*count)(*row) for row in tables]
    return slope,tables


def segment_phase(row,folder,slope,tables,bits,accumulate):
    a,b,k,n=row['start'],row['stop'],row['brackets'],row['total']
    raw=(folder/row['file']).read_bytes()
    assert len(raw)==8*k and 0<=k<=n and hashlib.sha256(raw).hexdigest()==row['sha256']
    centers=array('Q')
    assert centers.itemsize==8
    centers.frombytes(raw)
    if sys.byteorder!='little':
        centers.byteswap()
    left,right=accumulate(centers,a,b,TICKS,slope,bits,tables)
    assert left<=right
    v=arb(a)
    err=2*k*(arb(TICKS)/(SCALE*v**2)+arb(1)/UNIT)+k/v**2+k/(2*v**3)+2*(n-k)/v
    return [lower_int((2*arb(left)/(UNIT*TRIG)-err)*NORM),
            upper_int((2*arb(right)/(UNIT*TRIG)+err)*NORM)]


def phase_base(table, bands, library, independent):
    value=low_zero_sum(table,independent,input_value=X)
    return dict(low=[integral(value.lower().floor()),upper(value)],
                first_high=high_zero_sum(bands,16 if independent else 15,library,input_value=X))


def verify(data,directory,independent=False,raw=None,library=None,table=None,bands=None):
    bits=224 if independent else 192
    phase_bits=16 if independent else 15
    ctx.prec=bits
    start=START
    config=data['phases'][str(bits)]
    assert data['x']==X and data['prime']==PRIME and data['height_limit']==HEIGHT_LIMIT
    if table is not None:
        assert phase_base(table,bands,library,independent)==config['base']
    if raw is not None:
        slope,tables=phase_tables(phase_bits,library is not None)
        accumulate=c_sums(library) if library is not None else python_sums
    low=arb(config['base']['low'][0]+config['base']['first_high'][0])/(X*X)
    total=brackets=lower_sum=0
    for row in data['segments']:
        a,b,k,n=row['start'],row['stop'],row['brackets'],row['total']
        assert a==start and b==a+CHUNK and b<=HEIGHT_LIMIT and row['direct_checks']==9
        assert row['file']==f'zeros-{a}-{b}.bin' and len(row['sha256'])==64
        assert 0<=k<=n==zero_count_through(b)-zero_count_through(a)
        span=row['phases'][str(bits)]
        if raw is not None:
            assert segment_phase(row,raw,slope,tables,phase_bits,accumulate)==span
        assert span[0]<=span[1]
        lower_sum+=span[0]
        total+=n
        brackets+=k
        start=b
    assert start==data['stop'] and total==zero_count_through(start)-zero_count_through(START)
    assert brackets==data['brackets'] and total==data['total']
    low+=arb(lower_sum)/NORM
    cnum,theta,cells=(2200,285,4096) if independent else (2175,280,2048)
    rad=normalized_radius(X,start,cnum,theta,cells,independent)
    result=upper_int(10000*(rad-low))
    assert result==config['upper_ten_thousandths']
    limits=required_psi_hundredths(X,PRIME**4,independent)
    assert limits==data['required_hundredths'] and result<100*limits[0]
    prior=json.loads((directory/'fourth-lattice-certificate.json').read_text())['result']
    assert [X,PRIME] in prior['prime_square_candidates']
    remaining=[pair for pair in prior['prime_square_candidates'] if pair!=[X,PRIME]]
    assert remaining==data['remaining'] and prior['composite_prime_powers']==152043591
    return result,remaining


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--certificate',type=Path,default=BASE/'shifted-chebyshev-certificate.json')
    p.add_argument('--directory',type=Path,default=BASE)
    p.add_argument('--independent',action='store_true')
    p.add_argument('--raw',type=Path,help='directory containing the additional binary zero brackets')
    p.add_argument('--library',type=Path,help='optional compiled grid_signs.c for phase sums')
    p.add_argument('--zero-table',type=Path)
    p.add_argument('--earlier-bands',type=Path,nargs=5)
    opts=p.parse_args()
    if not __debug__ or bool(opts.zero_table)!=bool(opts.earlier_bands):
        p.error('Use assertions and provide both the low-zero table and the five older bands for a full replay')
    data=json.loads(opts.certificate.read_text())
    value,pairs=verify(data,opts.directory,opts.independent,opts.raw,opts.library,opts.zero_table,opts.earlier_bands)
    print('Upper bound in ten-thousandths:',value,'Remaining possible pairs:',pairs)
