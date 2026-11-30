"""Compare entire fixed-point Hardy Z enclosures with direct high-precision FLINT values."""
import argparse
from array import array
from concurrent.futures import ProcessPoolExecutor
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import sys

from flint import acb, arb, ctx
import grid_zeros as grid


def initialize(library, cert):
    grid.initialize(library,cert.get('bound_height',cert['stop']),cert['radius'],cert['samples'],cert['width'],cert['bits'])
    grid.LIB.grid_score.restype=C.c_int64
    grid.LIB.grid_score.argtypes=[C.c_uint64]*5 + [C.c_int64,C.c_uint,
        C.POINTER(C.c_uint64),C.POINTER(C.c_int32),C.POINTER(C.c_int32)]


def python_score(q,start,n,params):
    p0,p1,p2,correction=params
    u=q-start
    phase=p0+u*(p1+u*p2)
    score=correction
    for j in range(n):
        ix=((phase-q*grid.LOGS[j])%grid.TURN)>>42
        k,f=divmod(ix,256)
        score+=grid.WEIGHTS[j]*((256-f)*grid.COSINES[k]+f*grid.COSINES[k+1])
    return score


def audit_segment(task):
    folder,row=task
    raw=(folder/row['file']).read_bytes()
    if sha256(raw).hexdigest()!=row['sha256']:
        raise ArithmeticError('Zero segment digest differs')
    centers=array('Q')
    centers.frombytes(raw)
    if sys.byteorder!='little':
        centers.byteswap()
    if not centers:
        return 0
    # Select interior positions distinct from the scanner's regularly spaced checks.
    offsets=sorted({len(centers)*n//101 for n in (7,21,41,63,78,96)})
    checked=0
    for i in offsets:
        center=centers[i]
        left=row['start']+((center//grid.SCALE-row['start'])//grid.WIDTH)*grid.WIDTH
        width=min(grid.WIDTH,row['stop']-left)
        n,*params,err=grid.local_data(left,width)
        signs=[]
        for q in (center-grid.RADIUS,center,center+grid.RADIUS):
            args=(q-left*grid.SCALE,left*grid.SCALE,*params,n,grid.LOGS,grid.WEIGHTS,grid.COSINES)
            score=grid.LIB.grid_score(*args)
            if q==center and score!=python_score(q,left*grid.SCALE,n,params):
                raise ArithmeticError(f'Python integer sum differs at {q}')
            with ctx.workprec(192):
                t=arb(q)/grid.SCALE
                angle=acb(arb(1)/4,t/2).lgamma().imag-t*arb.pi().log()/2
                s,c=angle.sin_cos()
                zeta=acb(arb(1)/2,t).zeta()
                value=(c*zeta.real-s*zeta.imag)*grid.RAW
                if not (score-err<=value and value<=score+err):
                    raise ArithmeticError(f'Hardy Z enclosure disagrees at tick {q}')
                signs.append(1 if score>err else -1 if score < -err else 0)
            checked+=1
        if signs[0]*signs[-1]!=-1:
            raise ArithmeticError('Endpoints did not reproduce two strict signs')
    return checked


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--certificates',type=Path,nargs='+',required=True)
    p.add_argument('--library',type=Path,default=Path(__file__).with_name('grid_signs.so'))
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    out=[]
    for path in args.certificates:
        cert=json.loads(path.read_text())
        with ProcessPoolExecutor(args.workers,initializer=initialize,initargs=(args.library,cert)) as pool:
            checks=sum(pool.map(audit_segment,[(path.parent,r) for r in cert['segments']]))
        out.append(dict(start=cert['start'],stop=cert['stop'],value_enclosures=checks,
                        python_integer_sums=checks//3))
        print(cert['stop'],checks,'direct value enclosures checked',flush=True)
    args.output.write_text(json.dumps(out,indent=2)+'\n')
