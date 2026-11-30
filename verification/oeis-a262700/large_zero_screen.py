"""Use certified zero brackets and an integer trigonometric sum to enclose pi(y^4)."""
import argparse
from array import array
from concurrent.futures import ProcessPoolExecutor
import csv
import json
from pathlib import Path

from flint import arb, ctx

from certify_zeros import COUNT, CUT, RADIUS, SCALE, TABLE_DIGEST, read_centers
from zero_screen import interval_from_zero_sum


def sine_table(bins, unit):
    values = array('q')
    for k in range(bins):
        true_value = (arb(2*k)/bins).sin_pi() * unit
        # Pick a nearby integer, then check its error with the full interval.
        integer = int(true_value.mid().floor().unique_fmpz())
        integer = max(-unit, min(unit, integer))
        if not abs(true_value-integer) < 2:
            raise ArithmeticError(f'Sine table entry {k} exceeds its permitted error')
        values.append(integer)
    return values


def weight_bounds(centers, unit):
    weights = array('q')
    sum_up = sum_squared_up = 0
    for q in centers:
        weights.append(unit*SCALE // q)
        denominator = q-RADIUS
        up = (unit*SCALE+denominator-1) // denominator
        sum_up += up
        sum_squared_up += up*up
    return weights, arb(sum_up)/unit, arb(sum_squared_up)/unit**2


def init_worker(centers, weights, sines, first_bound, second_bound, settings):
    global DATA
    bits, _, _, _ = settings
    ctx.prec = bits
    # Transmit integer numerators across processes, preserving bounds on every platform.
    unit = settings[2]
    DATA = (centers, weights, sines, arb(first_bound)/unit, arb(second_bound)/unit**2, settings)


def integer_zero_sum(y, centers, weights, sines, b1, b2, settings):
    _, shift, weight_unit, trig_unit = settings
    bins = len(sines)
    log_n = arb(y**4).log()
    scale = 1 << shift
    tau = 2*arb.pi()
    slope_value = bins*scale*log_n/(SCALE*tau)
    slope = int(slope_value.lower().floor().unique_fmpz())
    if not (slope <= slope_value and slope_value < slope+1):
        raise ArithmeticError('Unable to certify the phase coefficient')
    mask = bins-1
    total = sum(w*sines[((q*slope) >> shift) & mask] for q, w in zip(centers, weights))
    radius = arb(RADIUS)/SCALE
    phase_error = log_n*radius + (tau/bins)*(1+arb(centers[-1])/scale)
    sum_error = b1*(phase_error+arb(2)/trig_unit) + arb(len(centers))/weight_unit + radius*b2
    root = y*y
    # Replace 1/(1/2+i*g) by 1/(i*g); include the -1 in the smoothed formula's numerator.
    error = 2*root*sum_error + root*b2 + 2*b1
    center = arb(2*root*total)/(weight_unit*trig_unit)
    return (center-error).union(center+error)


def enclose_row(row):
    z, x, y, v = row
    signed = integer_zero_sum(y, *DATA)
    lo, hi = interval_from_zero_sum(y, signed, DATA[3], CUT, 96)
    assert lo <= hi
    return z, x, y, v, lo, hi, int(v < lo or v > hi)


def run(table, screen, certificate, output, workers, bits, bins, shift):
    if not __debug__ or bits < 112 or bins < 128 or bins & (bins-1) or shift < 64:
        raise ValueError('Unsupported precision or sine-table parameters')
    cert = json.loads(certificate.read_text())
    expected = dict(compressed_sha256=TABLE_DIGEST, cutoff=CUT, exact_zero_count=COUNT,
                    disjoint_sign_changes=COUNT, ordinate_scale=SCALE, radius_in_units=RADIUS)
    if cert != expected:
        raise ValueError('Missing or incompatible full Hardy sign-change certificate')
    ctx.prec = bits
    centers = read_centers(table)
    weight_unit, trig_unit = 2**40, 2**30
    weights, b1, b2 = weight_bounds(centers, weight_unit)
    # Each input is dyadic, so the two numerators are reconstructed exactly.
    first = int((b1*weight_unit).unique_fmpz())
    second = int((b2*weight_unit**2).unique_fmpz())
    params = (centers, weights, sine_table(bins, trig_unit), first, second,
              (bits, shift, weight_unit, trig_unit))
    cases = json.loads(screen.read_text())['product_cases']
    with ProcessPoolExecutor(max_workers=workers, initializer=init_worker, initargs=params) as pool:
        rows = list(pool.map(enclose_row, cases))
    with output.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(('z','x','y','required','lower','upper','excluded'))
        writer.writerows(rows)
    print(f'{sum(row[-1] for row in rows)} of {len(rows)} candidate triples excluded.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('table','screen','certificate','output'):
        p.add_argument('--'+name, type=Path, required=True)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--bits', type=int, default=160)
    p.add_argument('--bins', type=int, default=65_536)
    p.add_argument('--shift', type=int, default=80)
    args = p.parse_args()
    run(args.table, args.screen, args.certificate, args.output, args.workers, args.bits,
        args.bins, args.shift)
