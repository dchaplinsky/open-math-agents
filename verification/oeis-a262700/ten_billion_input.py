"""Enclose the possible square roots for pi((10^10)^4) using certified zeta zeros."""
import argparse
import json
from math import isqrt, prod
from pathlib import Path

from flint import arb, ctx

from grid_enclosures import extend_zero_sums
from prime_modulus_pairs import prime_list

from certify_zeros import COUNT, CUT, RADIUS, SCALE, TABLE_DIGEST, read_centers
from direct_check import enclosures
from large_zero_screen import integer_zero_sum, sine_table, weight_bounds
from zero_screen import low_sum


BASE = Path(__file__).resolve().parent
INPUT = 10**10
ANCHOR = 10**28
PI_ANCHOR = 157_589_269_275_973_410_412_739_598


def theta_error(v):
    log_v = v.log()
    return v.sqrt() * log_v * (log_v - log_v.log()) / (8 * arb.pi())


def low_zero_sum(table, direct, input_value=INPUT):
    """Enclose the signed sum of t^rho/rho over the certified low zeros."""
    certificate = json.loads((BASE / 'zero-certificate.json').read_text())
    expected = dict(compressed_sha256=TABLE_DIGEST, cutoff=CUT, exact_zero_count=COUNT,
                    disjoint_sign_changes=COUNT, ordinate_scale=SCALE, radius_in_units=RADIUS)
    if certificate != expected:
        raise ValueError('The zero-isolation certificate does not match the table parameters')
    centers = read_centers(table)
    if direct:
        value = low_sum(enclosures(centers), arb(input_value**4).log(), input_value**2)
    else:
        unit, trig = 2**40, 2**30
        weights, b1, b2 = weight_bounds(centers, unit)
        value = integer_zero_sum(input_value, centers, weights, sine_table(2**14, trig), b1, b2,
                                 (ctx.prec, 96, unit, trig))
    # Both routines enclose the sum of (t^rho - 1)/rho. The missing conjugate
    # pairs sum to a positive number bounded by the reciprocal-square sum.
    return value.union(value + arb(1)/4)


def reciprocal_square_bound(height, error_constant):
    bound = ((height/(2*arb.pi())).log()+1) / (arb.pi()*height)
    return bound + 2*error_constant*(2*height.log()+arb(1)/2)/height**2


def log_window_saving(height, cutoff, bins, error_constant):
    """Certify the saving from the sine factor in the logarithmic average."""
    if bins < 16 or bins > 512 or bins % 16 or not height/16 > cutoff:
        raise ValueError('The window needs a multiple of 16 bins and a cutoff below height/16')
    step = arb(1)/bins
    tau = 2*arb.pi()
    saving = arb(0)
    for i in range(bins//16, 128*bins):
        a, b = i*step, (i+1)*step
        if i < bins:
            gain = a-a.sin()
        else:
            gain = 1-abs(((a+b)/2).sin())-step/2
        if not gain > 0:
            continue
        left, right = a*height, b*height
        count = (right*((right/tau).log()-1)-left*((left/tau).log()-1))/tau
        count -= error_constant*(left.log()+right.log())
        if count > 0:
            saving += count*gain/b**2
    return 2*saving/height


def roots_from_zero_sum(signed, cutoff, zero_count, window_bins=0):
    t, a = arb(INPUT**4), arb(ANCHOR)
    h = 27 * INPUT**2
    height = arb(2 * INPUT**4 // h)
    low = arb(cutoff)
    tau = 2 * arb.pi()
    error_constant = arb(28)/100

    # Partial summation of N(u) with |N(u) - F(u)| <= 0.28 log u.
    middle = ((height/tau).log()**2 - (low/tau).log()**2) / tau
    middle += 2 * error_constant * (height.log()/height + (2*low.log()+1)/low)
    tail = reciprocal_square_bound(height, error_constant)
    if window_bins:
        delta = 2/height
        half_exp = (delta/2).exp()
        correction = half_exp*reciprocal_square_bound(low, error_constant)/2
        saving = log_window_saving(height, low, window_bins, error_constant)
        radius = t*delta*delta.exp()/2 + 3
        radius += t.sqrt()*(zero_count*delta*half_exp + middle + height*tail + correction - saving)
    else:
        radius = arb(h)/2 + zero_count*h/(t-h).sqrt() + (t+h).sqrt()*middle
        radius += 2*(t+h)*(t+h).sqrt()*tail/h + 3
    psi = (-signed - radius).union(-signed + radius)
    # The square prime powers contribute theta(sqrt(t)). For all higher
    # powers theta(v) <= v log v, and there are at most log_2(t) terms.
    powers_error = theta_error(t.sqrt())
    higher = t.root(3) * t.log()**2 / arb(2).log()
    theta = (psi - t.sqrt() - powers_error - higher).union(psi - t.sqrt() + powers_error)

    # Bound the partial summation integral anchored at 10^28.
    if not a.sqrt().log()**2 / (8*arb.pi()) < a.sqrt().sqrt():
        raise ArithmeticError('Square prime-power estimate failed at the anchor')
    if not a.log()**2 < arb(2).log()*a.root(6):
        raise ArithmeticError('Higher prime-power estimate failed at the anchor')
    integral = (9 + 4/a.log()) * t.sqrt() / a.log()**2
    anchor_uncertainty = theta_error(a) / a.log()
    center = t.li() + PI_ANCHOR - a.li() + theta/t.log()
    error = integral + anchor_uncertainty
    lower = int((center-error).lower().ceil().unique_fmpz())
    upper = int((center+error).upper().floor().unique_fmpz())
    return lower, upper, isqrt(lower-1)+1, isqrt(upper)


def possible_roots(table, direct, certificates=(), library=None, bin_bits=15, workers=1, window_bins=0):
    signed = low_zero_sum(table, direct)
    cutoff, zero_count = CUT, COUNT
    if certificates:
        cases = [(0, 0, INPUT, 0, 0, 0)]
        moments, _, cutoff, _, extra_count = extend_zero_sums(
            cases, certificates, library, ctx.prec, bin_bits, workers)
        # Each conjugate pair contributes 1/(1/4 + gamma^2) to the missing
        # constant. The sum over all positive ordinates is less than 1/4.
        signed += moments[0][1] + arb(0).union(arb(1)/4)
        zero_count += extra_count
    return roots_from_zero_sum(signed, cutoff, zero_count, window_bins)


def nonresidue_bound(lower, upper):
    """Apply Lamzouri, Li and Soundararajan, Theorem 1.1, to the unknown modulus 8*pi(t)."""
    primes = prime_list(103)
    if not prod(primes[:-1]) <= 8*lower <= 8*upper < prod(primes):
        raise ArithmeticError('Unexpected range for the number of distinct prime factors')
    low_log, high_log = arb(8*lower).log(), arb(8*upper).log()
    weight = sum(arb(p).log()/(p-1) for p in primes[:-1])
    a = 2*low_log.log()-arb(8)/5-weight
    b = 2*high_log.log()+3+2*(len(primes)-1)*high_log.log()**2/low_log-2*a
    if not a > 0 or not b > 0:
        raise ArithmeticError('The auxiliary character bounds are outside the verified range')
    return int(((high_log+b)**2).upper().floor().unique_fmpz())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('zero_table', type=Path, help='Odlyzko zeros6.gz with the published digest')
    parser.add_argument('--direct', action='store_true', help='sum sine and cosine balls at each zero')
    parser.add_argument('--bits', type=int, default=192)
    parser.add_argument('--certificates', type=Path, nargs='+', help='ordered certificates for additional zero brackets')
    parser.add_argument('--library', type=Path, default=BASE/'grid_signs.so')
    parser.add_argument('--bin-bits', type=int, default=15)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--window-bins', type=int, default=0,
                        help='use a logarithmic average with this many subdivisions per unit')
    args = parser.parse_args()
    if args.bits < 160:
        parser.error('use at least 160 bits')
    ctx.prec = args.bits
    lo, hi, first, last = possible_roots(args.zero_table, args.direct, args.certificates, args.library,
                                          args.bin_bits, args.workers, args.window_bins)
    print(f'Prime count in [{lo}, {hi}].')
    print(f'Possible positive square roots {first} through {last} ({last-first+1} integers).')
    t = arb(INPUT**4)
    center, scale = t.li(), t.sqrt()/t.log()
    m = isqrt(int(center.floor().unique_fmpz()))
    below, above = (center-m*m)/scale, ((m+1)**2-center)/scale
    if not (below > 9 and above > 10):
        raise ArithmeticError('The logarithmic-integral square separation failed')
    print(f'li(10^40) is between the squares of {m} and {m+1}.')
    print(f'Gaps in units of sqrt(t)/log(t) are {below} below and {above} above.')
    print(f'If the count is a nonsquare, it is a nonresidue at some prime through {nonresidue_bound(lo, hi):,}.')


if __name__ == '__main__':
    main()
