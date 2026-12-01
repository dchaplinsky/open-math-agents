"""Screen every powerful output root through one trillion at all integer inputs."""
import argparse
from bisect import bisect_left, bisect_right
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from struct import Struct

from flint import arb, ctx

from audit import enclosure
from composite_output_roots import johnston_interval
from power_window_counts import candidates
from prime_count_bits import prime_sieve
from screen import count_bounds

LIMIT = 10**12
FIRST = 25_474
STOP = 2_800_000
TIGHT_END = 56_234
SCALE = 2**40
DIR = Path(__file__).resolve().parent


def squarefree_cubes():
    """Use the unique representation a squared times a squarefree b cubed."""
    cap = 10_000
    assert cap**3 == LIMIT
    free = bytearray([1]) * (cap + 1)
    for d in range(2, isqrt(cap) + 1):
        step = d*d
        free[step::step] = bytes(len(free[step::step]))
    roots = []
    for b in range(1, cap + 1):
        if free[b]:
            cube = b**3
            roots.extend(cube*a*a for a in range(1, isqrt(LIMIT//cube) + 1))
    return sorted(roots)


def by_prime_factors():
    """Build the same integers by ordering their distinct primes and all exponents >= 2."""
    primes = [p for p, flag in enumerate(prime_sieve(isqrt(LIMIT))) if flag]
    roots = []

    def visit(value, first_prime):
        roots.append(value)
        stop = bisect_right(primes, isqrt(LIMIT//value))
        for i in range(first_prime, stop):
            p = primes[i]
            child = value * p*p
            while child <= LIMIT:
                visit(child, i+1)
                child *= p

    visit(1, 0)
    roots.sort()
    return roots


def exact_interval(x, independent):
    if x**4 <= 2169*10**22:
        return enclosure(x) if independent else count_bounds(x)
    lo, hi = johnston_interval(x, independent)
    return int(lo.lower().ceil().unique_fmpz()), int(hi.upper().floor().unique_fmpz())


def block_intervals(base, end):
    """Enclose pi(x^4) throughout one integer block with a rational Taylor polynomial."""
    u = arb(base).log()
    inv = 1/u
    derivatives = [(4*u).ei(), base**3*inv, base**2*(3*inv-inv**2)/2,
                   base*(6*inv-5*inv**2+2*inv**3)/6,
                   (6*inv-11*inv**2+12*inv**3-6*inv**4)/24]
    coefficients = []
    for coeff in derivatives:
        scaled = SCALE*coeff
        integer = int(scaled.lower().floor().unique_fmpz())
        assert arb(integer) <= scaled and scaled < integer + 2
        coefficients.append(integer)
    a0,a1,a2,a3,a4 = coefficients
    width = end-base
    rounding = (2*sum(width**j for j in range(5))+SCALE-1)//SCALE
    taylor = (width**5 + 120*base-1)//(120*base)
    error = end**2 * arb(end).log() / (2*arb.pi())
    margin = int(error.upper().ceil().unique_fmpz()) + taylor + rounding + 3
    assert u>10 and 2657 <= base**4 and end**4 <= 1101*10**23
    for h in range(width+1):
        center = ((((a4*h+a3)*h+a2)*h+a1)*h+a0)//SCALE
        yield center-margin, center+margin


def screen(ledger, independent):
    ctx.prec = 192 if independent else 128
    roots = by_prime_factors() if independent else squarefree_cubes()
    assert roots[0] == 1 and roots[-1] == LIMIT
    assert all(m < n for m,n in zip(roots,roots[1:]))
    digest = sha256()
    pack = Struct(">Q").pack
    for m in roots:
        digest.update(pack(m))
    strict = candidates(ledger/'power-window-candidates.csv')
    stop_lower = exact_interval(STOP, independent)[0]
    assert stop_lower > LIMIT**2
    pairs = []
    def keep(x,m):
        return x>TIGHT_END or strict.get(x)==m
    if independent:
        # Successive prime-count intervals are disjoint, so the pointer advances.
        index = 0
        prev_hi = 0
        for x in range(FIRST, STOP):
            lo, hi = exact_interval(x, True)
            assert prev_hi < lo <= hi
            prev_hi = hi
            index = bisect_left(roots, isqrt(lo-1)+1, lo=index)
            while index<len(roots) and roots[index]**2 <= hi:
                if keep(x,roots[index]):
                    pairs.append([x,roots[index]])
                index += 1
    else:
        for base in range(FIRST, STOP, 256):
            for h,(lo,hi) in enumerate(block_intervals(base, min(base+255,STOP-1))):
                x = base+h
                i,j = bisect_left(roots,isqrt(lo-1)+1),bisect_right(roots,isqrt(hi))
                if i<j:
                    lower, upper = exact_interval(x, False)
                    for m in roots[i:j]:
                        if lower<=m*m<=upper and keep(x,m):
                            pairs.append([x,m])
    return {"limit":LIMIT, "first_input":FIRST, "stop_input":STOP,
            "lower_at_stop":stop_lower, "root_count":len(roots),
            "root_list_sha256":digest.hexdigest(), "candidates":pairs}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent",action="store_true")
    parser.add_argument("--directory",type=Path,default=DIR)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Verification requires assertions")
    data = screen(args.directory,args.independent)
    if args.output:
        args.output.write_text(json.dumps(data,indent=2)+"\n")
    else:
        stored = json.loads((args.directory/'powerful-root-certificate.json').read_text())
        assert data == stored['screen']
    print(f"{data['root_count']:,} powerful roots, {len(data['candidates'])} remaining pairs",flush=True)
    print("First pairs",data['candidates'][:8],flush=True)
