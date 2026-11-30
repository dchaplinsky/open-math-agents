"""Combine certified zero brackets, count the missing zeros, and enclose each candidate prime count."""
import argparse
from array import array
from concurrent.futures import ProcessPoolExecutor
import csv
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import sys

from flint import arb, ctx
from certify_zeros import COUNT, CUT, TABLE_DIGEST, RADIUS as OLD_RADIUS, SCALE as OLD_SCALE, hardy_sign, read_centers
from large_zero_screen import integer_zero_sum, sine_table, weight_bounds
from integrated_bounds import tighten
from zero_screen import interval_from_zero_sum
from grid_zeros import SCALE, TURN, approx, integral, upper

COLS=('z','x','y','required','lower','upper','excluded')
WEIGHT_UNIT=2**40


def make_base(args):
    if args.bits<112 or not 8<=args.bin_bits<=18 or args.shift<64:
        raise ValueError('Unsupported precision or low-zero table parameters')
    ctx.prec=args.bits
    record=json.loads(args.certificate.read_text())
    if record!=dict(compressed_sha256=TABLE_DIGEST,cutoff=CUT,exact_zero_count=COUNT,
                    disjoint_sign_changes=COUNT,ordinate_scale=OLD_SCALE,radius_in_units=OLD_RADIUS):
        raise ValueError('Incompatible low-zero certificate')
    centers=read_centers(args.table)
    weights,b1,b2=weight_bounds(centers,WEIGHT_UNIT)
    trigs=sine_table(2**args.bin_bits,2**30)
    settings=(args.bits,args.shift,WEIGHT_UNIT,2**30)
    cases=json.loads(args.screen.read_text())['product_cases']
    rows=[]
    for z,x,y,v in cases:
        signed=integer_zero_sum(y,centers,weights,trigs,b1,b2,settings)
        rows.append([z,x,y,v,integral(signed.lower().floor()),upper(signed)])
    value=dict(cut=CUT,reciprocal_numerator=upper(b1*WEIGHT_UNIT),weight_unit=WEIGHT_UNIT,
               bits=args.bits,bin_bits=args.bin_bits,shift=args.shift,rows=rows)
    args.output.write_text(json.dumps(value,indent=2)+'\n')


def moment_init(library, bits, bin_bits, cases):
    global LIB, SLOPES, SIN_TABLE, BITS, NARGS
    ctx.prec=bits
    NARGS=len(cases)
    BITS=bin_bits
    tau=2*arb.pi()
    slopes=[approx(TURN*arb(y**4).log()/(SCALE*tau)) for _,_,y,_,_,_ in cases]
    SLOPES=(C.c_uint64*NARGS)(*slopes)
    tbl=sine_table(2**BITS,2**20)
    SIN_TABLE=(C.c_int32*len(tbl))(*tbl)
    LIB=C.CDLL(str(library.resolve()))
    LIB.moments.restype=C.c_int
    LIB.moments.argtypes=[C.POINTER(C.c_uint64),C.c_uint64,C.c_uint64,C.c_uint64,C.c_uint,
        C.POINTER(C.c_uint64),C.c_int,C.c_uint,C.POINTER(C.c_int32),C.POINTER(C.c_int64)]


def one_segment(task):
    folder,r,radius=task
    a,b=r['start'],r['stop']
    log_pi=arb.pi().log()
    for endpoint in (a,b):
        hardy_sign(arb(endpoint),log_pi)
    total=integral(arb(b).zeta_nzeros())-integral(arb(a).zeta_nzeros())
    raw=(folder/r['file']).read_bytes()
    size=r['brackets']
    if (r['total']!=total or not 0<=size<=total or sha256(raw).hexdigest()!=r['sha256']
            or len(raw)!=8*size or size*(WEIGHT_UNIT//a)*(2**20) >= 2**63):
        raise ArithmeticError('Incompatible or out-of-range zero segment')
    values=array('Q')
    values.frombytes(raw)
    if sys.byteorder!='little':
        values.byteswap()
    if values.itemsize!=8:
        raise ArithmeticError('Unexpected array width')
    vv=(C.c_uint64*size).from_buffer(values)
    out=(C.c_int64*NARGS)()
    if LIB.moments(vv,size,a,b,radius,SLOPES,NARGS,BITS,SIN_TABLE,out):
        raise ValueError('Invalid or overlapping brackets')
    return a,total,size,radius,list(out)


def extend_zero_sums(cases, certificates, library, bits, bin_bits, workers):
    """Extend fixed-height signed sums of (t**rho - 1)/rho using verified grid brackets."""
    ctx.prec=bits
    if bits<96 or not 8<=bin_bits<=18 or not certificates or workers<1:
        raise ValueError('Unexpected grid precision, segment list, or worker count')
    tasks=[]
    expect=CUT
    for path in certificates:
        rec=json.loads(path.read_text())
        if rec['scale']!=SCALE or rec['start']!=expect or not 0<rec['radius']<SCALE:
            raise ValueError('Unexpected zero certificate')
        for row in rec['segments']:
            if not expect==row['start']<row['stop']:
                raise ValueError('Gap or overlap between segments')
            expect=row['stop']
            tasks.append((path.parent,row,rec['radius']))
        if expect!=rec['stop']:
            raise ValueError('Incomplete zero certificate')
    V=expect
    weighted_phase=reciprocal_known=reciprocal_sq=reciprocal_shift=reciprocal_missing=arb(0)
    brackets=total=0
    sums=[0]*len(cases)
    with ProcessPoolExecutor(workers,initializer=moment_init,
            initargs=(library,bits,bin_bits,cases)) as pool:
        for a,count,known,ticks,mom in pool.map(one_segment,tasks):
            rad=arb(ticks)/SCALE
            one=arb(known)/a
            two=one/a
            weighted_phase+=one*rad
            reciprocal_known+=one
            reciprocal_sq+=two
            reciprocal_shift+=two*rad
            reciprocal_missing+=arb(count-known)/a
            total+=count
            brackets+=known
            sums=[x+y for x,y in zip(sums,mom)]
    if total!=integral(arb(V).zeta_nzeros())-COUNT:
        raise ArithmeticError('Intermediate zero counts are inconsistent')
    additional_reciprocals=reciprocal_known+reciprocal_missing
    trig_error=2*arb.pi()*(arb(1)/2**bin_bits+arb(2*V*SCALE)/TURN)+arb(2)/2**20
    records=[]
    for row,acc in zip(cases,sums):
        z,x,y,target,base_lo,base_hi=row
        s=y*y
        L=arb(y**4).log()
        sin_error=L*weighted_phase+trig_error*reciprocal_known+arb(brackets)/WEIGHT_UNIT+reciprocal_shift
        err=2*s*sin_error+s*reciprocal_sq+2*reciprocal_known+2*(s+1)*reciprocal_missing
        center=arb(2*s*acc)/(WEIGHT_UNIT*2**20)
        S=arb(base_lo).union(arb(base_hi))+(center-err).union(center+err)
        records.append((row,S))
    return records,additional_reciprocals,V,brackets,total


def enclose(args):
    ctx.prec=args.bits
    base=json.loads(args.base.read_text())
    if base['cut']!=CUT or base['weight_unit']!=WEIGHT_UNIT:
        raise ValueError('Unexpected low-zero base')
    moments,extra,V,brackets,total=extend_zero_sums(base['rows'],args.certificates,args.library,
                                                    args.bits,args.bin_bits,args.workers)
    B1=arb(base['reciprocal_numerator'])/WEIGHT_UNIT+extra
    records=[]
    for row,S in moments:
        z,x,y,target,_,_=row
        lo,hi=interval_from_zero_sum(y,S,B1,V,args.kernel_bins)
        lo,hi=tighten(y**4,lo,hi,args.partition)
        records.append((z,x,y,target,lo,hi,int(not lo<=target<=hi)))
    with args.output.open('w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(COLS)
        w.writerows(records)
    print(f'{brackets:,} brackets among {total:,} additional zeros up to {V:,}; '
          f'{sum(r[-1] for r in records)} of {len(records)} cases excluded.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    cmds=p.add_subparsers(dest='action',required=True)
    low=cmds.add_parser('base')
    for name in ('screen','certificate','table','output'):
        low.add_argument('--'+name,type=Path,required=True)
    low.add_argument('--bits',type=int,default=160)
    low.add_argument('--bin-bits',type=int,default=16)
    low.add_argument('--shift',type=int,default=80)
    high=cmds.add_parser('enclose')
    high.add_argument('--base',type=Path,required=True)
    high.add_argument('--certificates',type=Path,nargs='+',required=True)
    high.add_argument('--output',type=Path,required=True)
    high.add_argument('--library',type=Path,default=Path(__file__).with_name('grid_signs.so'))
    high.add_argument('--bits',type=int,default=160)
    high.add_argument('--bin-bits',type=int,default=15)
    high.add_argument('--kernel-bins',type=int,default=128)
    high.add_argument('--partition',type=int,default=7)
    high.add_argument('--workers',type=int,default=1)
    args=p.parse_args()
    (make_base if args.action=='base' else enclose)(args)
