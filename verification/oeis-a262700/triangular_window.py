"""Check the triangular-window enclosure and the limits of absolute zero-tail bounds."""

import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path

from flint import arb, ctx

from grid_zeros import integral
from phase_brackets import HEIGHT, high_zero_sum
from ten_billion_input import ANCHOR, INPUT, PI_ANCHOR, low_zero_sum, reciprocal_square_bound, theta_error


BASE = Path(__file__).resolve().parent
CONFIGS = ((192, 512, 15), (224, 1024, 16))
ERROR_HUNDREDTHS = 28


def integer_bounds(lo, hi):
    return [integral(lo.lower().ceil()), integral(hi.upper().floor())]


def roots(bounds):
    return [isqrt(bounds[0]-1)+1, isqrt(bounds[1])]


@lru_cache(maxsize=8)
def quadrature_coefficients(bits, cells, start_divisor):
    """Coefficients of log(H/(2*pi)) and 1 in the finite tail integral."""
    if bits != ctx.prec or start_divisor not in (4, 8, 16, 32) or cells <= 0 or cells % start_divisor:
        raise ValueError('Invalid precision or quadrature mesh')
    slope = offset = arb(0)
    for i in range(cells//start_divisor, 128*cells):
        a, b = arb(i)/cells, arb(i+1)/cells
        mid = (a+b)/2
        u = 3*mid
        modulus = 2*((1-u.cos())**2+(u-u.sin())**2).sqrt()/u**2
        derivative = arb(1).min(1/a)
        excess = arb(1).min(modulus+derivative/(2*cells)) - int(i < cells)
        weight = (b/a).log()*excess
        slope += weight
        offset += weight*(a*b).log()/2
    return slope, offset


@lru_cache(maxsize=16)
def zero_count_through(cutoff):
    value = arb(cutoff).zeta_nzeros().unique_fmpz()
    if value is None:
        raise ArithmeticError('Could not isolate the number of zeros at the cutoff')
    return int(value)


def triangle_radius(q, cells, mean_shift=None, start_divisor=32, cutoff=HEIGHT):
    tau = 2*arb.pi()
    if cutoff < 15:
        raise ValueError('The zero-count estimate requires a cutoff above 2*pi')
    v = arb(cutoff)
    c = arb(27)/2 if mean_shift is None else arb(mean_shift)
    if not c > 0:
        raise ValueError('The mean shift must be positive')
    height = q/c
    if not v/height < arb(1)/start_divisor:
        raise ValueError('The verified cutoff must precede the quadrature')
    length = 3/height
    error_constant = arb(ERROR_HUNDREDTHS)/100
    # Charge F=1 up to H, then integrate the difference from this baseline.
    log_h = (height/tau).log()
    base = (log_h**2-(v/tau).log()**2)/tau
    slope, offset = quadrature_coefficients(ctx.prec, cells, start_divisor)
    extra = slope*log_h+offset
    end = arb(128)
    log_end = (height*end/tau).log()
    extra += 2*(log_end+1)/(3*end)+2*(log_end+arb(1)/2)/(9*end**2)
    variation = 2*error_constant*(3*v.log()+2)/v
    low_shift = 2*zero_count_through(cutoff)*(length/2).exp()/height
    tail_shift = (length/2).exp()*reciprocal_square_bound(v, error_constant)
    return c*length.exp()+3/q+low_shift+base+extra/arb.pi()+variation+tail_shift


def count_conversion(t):
    """Return P's central offset and two outward errors in prime-count units."""
    a = arb(ANCHOR)
    q = t.sqrt()
    square_integral = ((q.li()-q/q.log())-(a.sqrt().li()-a.sqrt()/a.sqrt().log()))/2
    center = t.li()+PI_ANCHOR-a.li()-q/t.log()-square_integral

    def primitive_error(u, v):
        return (arb(1)/2+3/u.sqrt())*v.sqrt()*(3+4/u.log())/u.log()**2

    mid = t/10**4
    integral = primitive_error(a, mid)+primitive_error(mid, t)
    integral += t.root(4)/(8*arb.pi())+3*t.root(3)/arb(2).log()
    error = integral+theta_error(a)/a.log()+theta_error(q)/t.log()
    last = (INPUT**4).bit_length()-1
    higher = arb(0)
    for j in range(3, last+1):
        v = t.root(j)
        higher += v*v.log()
    return center, error+higher/t.log(), error


def harmonic_bounds(v, b):
    """Lower bound for both signs of 1/|rho| and upper bound for both signs of 1/gamma."""
    tau = 2*arb.pi()
    error_constant = arb(ERROR_HUNDREDTHS)/100
    main = ((b/tau).log()**2-(v/tau).log()**2)/tau
    error = 2*error_constant*(b.log()/b+(2*v.log()+1)/v)
    return (main-error)/(1+1/(4*v**2)).sqrt(), main+error


def zero_count_bounds(v):
    tau = 2*arb.pi()
    main = v*((v/tau).log()-1)/tau+arb(7)/8
    error = arb(ERROR_HUNDREDTHS)*v.log()/100
    return main-error, main+error


def barrier(t, center, lower_error, upper_error, signed_low, signed_high):
    q = t.sqrt()
    scale = q/t.log()
    d = arb(1)/20
    b = arb(75)*10**17
    v = arb(HEIGHT)
    large_cutoff = 35*10**17
    larger = arb(large_cutoff)
    zeros = zero_count_bounds(b)[1]
    capacity = (1+2*(d/2).exp()*zeros)/q
    positive_capacity = (1+2*zeros+zeros/1000+2*zero_count_bounds(arb(1000))[1])/q
    if not (capacity < arb(995)/1000 and positive_capacity < arb(971)/1000):
        raise ArithmeticError('Zero count exceeds the main-term budget')
    # The trivial-zero and constant terms are included in the exact center.
    trivial = -(2*arb.pi()).log()-(1-t**-2).log()/2
    # Allow even an exact independent translation from psi to pi: the common
    # interval must survive for every possible true value of this correction.
    p_min = center+trivial/t.log()-signed_high/t.log()-lower_error
    p_max = center+trivial/t.log()-signed_low/t.log()+upper_error
    width, _ = harmonic_bounds(v, b)
    # Round inward: every point in this interval survives for every possible center.
    protected = [integral((p_max-scale*width).upper().ceil()),
                 integral((p_min+scale*width).lower().floor())]
    later_width, _ = harmonic_bounds(larger, b)
    _, center_shift = harmonic_bounds(v, larger)
    later_min = p_min-scale*(center_shift+10)
    later_max = p_max+scale*(center_shift+10)
    if not (width > arb(23619)/100 and later_width > 10 and center_shift < 227
            and lower_error < arb(22)*scale/1000 and upper_error < arb(22)*scale/1000
            and later_min > 1 and 2*later_max.sqrt()+1 < 20*scale):
        raise ArithmeticError('Cannot certify the common interval or square spacing')
    larger_count = zero_count_bounds(larger)[0]
    if not larger_count > 22*10**18:
        raise ArithmeticError('Cannot certify the zero-count lower bound')
    return {'protected_integers': protected, 'protected_roots': roots(protected),
            'large_cutoff': large_cutoff, 'zeros_below_large_cutoff_at_least': integral(larger_count.lower().ceil())}


def evaluate(config, low, high):
    bits, cells, _ = config
    ctx.prec = bits
    t = arb(INPUT**4)
    q = t.sqrt()
    if not (low[0] <= low[1] and high[0] <= high[1]):
        raise ValueError('Inverted signed endpoints')
    signed_low, signed_high = arb(low[0]+high[0]), arb(low[1]+high[1])
    radius = triangle_radius(q, cells)
    center, lower_error, upper_error = count_conversion(t)
    lo = center+(-signed_high-q*radius)/t.log()-lower_error
    hi = center+(-signed_low+q*radius)/t.log()+upper_error
    bounds = integer_bounds(lo, hi)
    first, last = roots(bounds)
    squares = [m*m for m in range(first, last+1)]
    residues = sorted({v % 256 for v in squares})
    if residues != [k*k for k in range(15)] or len(squares) != 26:
        raise ArithmeticError('The 26 square candidates or their residues changed')
    if len({v % 2**14 for v in squares}) == 26 or len({v % 2**15 for v in squares}) != 26:
        raise ArithmeticError('Candidate separation changed')
    other = squares[0]+2**68
    if bounds[1]-bounds[0] >= 2**69 or other > bounds[1] or isqrt(other)**2 == other:
        raise ArithmeticError('Unique reconstruction threshold changed')
    return {'prime_count': bounds, 'roots': [first, last], 'residues_mod_256': residues,
            'margin_above_excluded_square': bounds[0]-(first-1)**2,
            'method_limit': barrier(t, center, lower_error, upper_error, signed_low, signed_high)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=[192, 224], help='check only one precision')
    parser.add_argument('--zero-table', type=Path, help='recompute the signed sums from zeros6.gz and the five bands')
    parser.add_argument('--bands', type=Path, nargs=5, help='directories of regenerated binary brackets in height order')
    parser.add_argument('--library', type=Path, default=BASE/'grid_signs.so', help='compiled grid_signs.c for the 192-bit run')
    args = parser.parse_args()
    if bool(args.zero_table) != bool(args.bands):
        parser.error('Raw-data replay requires both --zero-table and --bands')
    records = json.loads((BASE/'triangular-window.json').read_text())
    for config in CONFIGS:
        bits, cells, bin_bits = config
        if args.bits and args.bits != bits:
            continue
        ctx.prec = bits
        record = records[str(bits)]
        if (record['cells'], record['phase_bits']) != (cells, bin_bits):
            raise ValueError('Certificate configuration mismatch')
        if args.zero_table:
            low_sum = low_zero_sum(args.zero_table, direct=(bits == 224))
            low = [integral(low_sum.lower().floor()), integral(low_sum.upper().ceil())]
            high = high_zero_sum(args.bands, bin_bits, args.library if bits == 192 else None)
            if low != record['low_sum'] or high != record['high_sum']:
                raise ArithmeticError('Raw zero sums disagree with the certificate')
        result = evaluate(config, record['low_sum'], record['high_sum'])
        if result != record['result']:
            raise ArithmeticError('Recorded enclosure or common interval differs')
        print(f'{bits} bits: {result["prime_count"]}; roots {result["roots"]}; '
              f'protected roots {result["method_limit"]["protected_roots"]}')


if __name__ == '__main__':
    main()
