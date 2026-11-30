"""Enclose the possible square roots for pi((10^10)^4) using certified zeta zeros."""
import argparse
import json
from math import isqrt
from pathlib import Path

from flint import arb, ctx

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


def low_zero_sum(table, direct):
    """Enclose the signed sum of t^rho/rho over the certified low zeros."""
    certificate = json.loads((BASE / 'zero-certificate.json').read_text())
    expected = dict(compressed_sha256=TABLE_DIGEST, cutoff=CUT, exact_zero_count=COUNT,
                    disjoint_sign_changes=COUNT, ordinate_scale=SCALE, radius_in_units=RADIUS)
    if certificate != expected:
        raise ValueError('The zero-isolation certificate does not match the table parameters')
    centers = read_centers(table)
    if direct:
        value = low_sum(enclosures(centers), arb(INPUT**4).log(), INPUT**2)
    else:
        unit, trig = 2**40, 2**30
        weights, b1, b2 = weight_bounds(centers, unit)
        value = integer_zero_sum(INPUT, centers, weights, sine_table(2**14, trig), b1, b2,
                                 (ctx.prec, 96, unit, trig))
    # Both routines enclose the sum of (t^rho - 1)/rho. The missing conjugate
    # pairs sum to a positive number bounded by the reciprocal-square sum.
    return value.union(value + arb(1)/4)


def possible_roots(table, direct):
    t, a = arb(INPUT**4), arb(ANCHOR)
    h = 27 * INPUT**2
    height = arb(2 * INPUT**4 // h)
    low = arb(CUT)
    tau = 2 * arb.pi()
    error_constant = arb(28)/100
    signed = low_zero_sum(table, direct)

    # Partial summation of N(u) with |N(u) - F(u)| <= 0.28 log u.
    middle = ((height/tau).log()**2 - (low/tau).log()**2) / tau
    middle += 2 * error_constant * (height.log()/height + (2*low.log()+1)/low)
    tail = ((height/tau).log()+1) / (arb.pi()*height)
    tail += 2 * error_constant * (2*height.log()+arb(1)/2) / height**2

    radius = arb(h)/2 + COUNT*h/(t-h).sqrt() + (t+h).sqrt()*middle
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('zero_table', type=Path, help='Odlyzko zeros6.gz with the published digest')
    parser.add_argument('--direct', action='store_true', help='sum sine and cosine balls at each zero')
    parser.add_argument('--bits', type=int, default=192)
    args = parser.parse_args()
    if args.bits < 160:
        parser.error('use at least 160 bits')
    ctx.prec = args.bits
    lo, hi, first, last = possible_roots(args.zero_table, args.direct)
    print(f'Prime count in [{lo}, {hi}].')
    print(f'Possible positive square roots {first} through {last} ({last-first+1} integers).')


if __name__ == '__main__':
    main()
