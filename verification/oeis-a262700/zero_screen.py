"""Enclose pi(y^4) for surviving targets using a smoothed explicit formula and certified zeros."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path

from flint import acb, arb, ctx


ZERO_COUNT = 16_384
SCALE = 2**32
ZERO_DIGEST = '6719554933502d44ee3786d315a35fac8af93281ba43266476e4d78148d8e5f0'
VERIFIED_HEIGHT = 3_000_000_000_000
ANCHOR = 10**19
MAX_N = 2169 * 10**22


def certified_zeros(path):
    if not path.exists():
        rows = []
        with ctx.workprec(80):
            for start in range(1, ZERO_COUNT + 2, 256):
                size = min(256, ZERO_COUNT + 2 - start)
                for z in acb.zeta_zeros(start, size):
                    scaled = z.imag * SCALE
                    lo = int(scaled.lower().floor().unique_fmpz())
                    hi = int(scaled.upper().ceil().unique_fmpz())
                    rows.append(f'{lo},{hi}\n')
        data = ''.join(rows).encode('ascii')
        if sha256(data).hexdigest() != ZERO_DIGEST:
            raise ArithmeticError('Regenerated zero enclosures differ from the reference file')
        path.write_bytes(data)
    data = path.read_bytes()
    if sha256(data).hexdigest() != ZERO_DIGEST:
        raise ValueError('Unexpected zero-enclosure digest')
    rows = [tuple(map(int, line.split(b','))) for line in data.splitlines()]
    assert len(rows) == ZERO_COUNT + 1
    cut = (rows[-2][1] // SCALE) + 1
    assert rows[-2][1] < cut*SCALE < rows[-1][0]
    zeros = [arb(lo).union(arb(hi)) / SCALE for lo, hi in rows[:-1]]
    return zeros, cut


def low_sum(zeros, log_n, sqrt_n):
    """Twice the real part of the unweighted, conjugate-paired (n^rho - 1)/rho sum."""
    total = arb(0)
    for g in zeros:
        sine, cosine = (g * log_n).sin_cos()
        total += ((sqrt_n*cosine - 1)/2 + sqrt_n*g*sine) / (g*g + arb(1)/4)
    return 2*total


def sinhc(x):
    return x.sinh() / x


def kernel(c, eps, height):
    return sinhc((c*c - (eps*height)**2).sqrt()) / sinhc(c)


def middle_sum(c, eps, cut, height, bins):
    """Positive-ordinate weighted reciprocal sum, including a possible zero at height."""
    # Split the high end evenly to capture the decay of the Logan kernel.
    stops = sorted({cut, height} | {height*i//bins for i in range(1, bins) if height*i//bins > cut})
    tau = 2*arb.pi()
    total = arb(0)
    for left, right in zip(stops, stops[1:]):
        # Büthe's Lemma 3 takes a half-open interval. Extend the last right endpoint by one.
        a = arb(left)
        b = arb(right + (right == height))
        reciprocal = ((b/tau).log()**2 - (a/tau).log()**2) / (2*tau) + 5*a.log()/a
        total += kernel(c, eps, a) * reciprocal
    return total


def psi_error(n, sqrt_n, log_n, signed, reciprocals, cut, c_int, height, bins):
    """Return lower and upper deviations of the half-weighted psi(n) from n."""
    c = arb(c_int)
    eps = c / height
    if not (c >= 3 and eps < arb(1)/1000 and cut < height <= VERIFIED_HEIGHT
            and n > 100 and log_n > 2 / abs(eps.log())):
        raise ValueError('Parameters outside the proven smoothed-formula bounds')
    # Büthe, Proposition 4, at alpha=0. The right limit of mu is 1/2.
    nu = c.bessel_i(1) / (2*c.sinh())
    b = eps * (-eps).exp() * n * nu
    if not b > 1:
        raise ValueError('Smoothing bound requires B > 1')
    smoothing = (2*eps).exp() * (log_n+eps) * (
        2*eps*n*nu/b.log() + arb(201)/100*eps*sqrt_n + (2*n*n).log().log()/2)

    # Proposition 3 bounds the far tail separately for n^rho and for 1 (using 2^Re(rho) >= 1).
    tail = (arb(16)/100) * (n+4)/c.sinh() * (arb(71)/100*(c*eps).sqrt()).exp()
    tail *= (3*c).log() * arb(height).log()
    middle = 2*(sqrt_n+1) * middle_sum(c, eps, cut, height, bins)
    lam = sinhc((c*c+(eps/2)**2).sqrt()) / sinhc(c)
    weighting = 2*(sqrt_n+1)*(1-kernel(c,eps,cut)/lam)*reciprocals
    # The constant, elementary log term and 8 eps |log eps| in Proposition 2 have sum in [-4,4].
    radius = smoothing + tail + middle + weighting + 4
    return -signed - radius, -signed + radius


def interval_from_zero_sum(y, signed, reciprocals, cut, bins):
    n_int = y**4
    if not ANCHOR <= n_int <= MAX_N:
        raise ValueError('Input outside the partial-summation range')
    n = arb(n_int)
    sqrt_n = y*y
    log_n = n.log()
    center_c = int(arb(sqrt_n).log().floor().unique_fmpz())
    lower, upper = None, None
    for c in (center_c+4, center_c+6):
        for width in (16, 24, 32, 48):
            height = min(VERIFIED_HEIGHT, c*sqrt_n//width)
            lo, hi = psi_error(n, sqrt_n, log_n, signed, reciprocals, cut, c, height, bins)
            lower = lo if lower is None else lower.max(lo)
            upper = hi if upper is None else upper.min(hi)

    # Remove prime powers. theta(sqrt(n)) lies in [sqrt(n)-1.95*y, sqrt(n)].
    # All further theta(n^(1/k)) are at most n^(1/3); the endpoint half-weight costs <= log(n)/2.
    theta_lo = lower - sqrt_n - n_int.bit_length()*n.root(3)
    theta_hi = upper - sqrt_n + arb(195)/100*y + log_n/2

    # Partial summation starting at a=10^19, using Büthe at a and Johnston throughout [a,n].
    a = arb(ANCHOR)
    log_a = a.log()
    anchor_lo = -a.sqrt()/log_a * (arb(195)/100 + arb(39)/(10*log_a) + arb(195)/(10*log_a**2))
    anchor_hi = arb(195)/100*a.sqrt()/log_a
    integral = (sqrt_n-a.sqrt()) / (4*arb.pi())
    li = n.li()
    lo = li + theta_lo/log_n + anchor_lo - integral - 4
    hi = li + theta_hi/log_n + anchor_hi + integral + 4
    return int(lo.lower().ceil().unique_fmpz()), int(hi.upper().floor().unique_fmpz())


def pi_interval(y, zeros, reciprocals, cut, bins):
    return interval_from_zero_sum(y, low_sum(zeros, arb(y**4).log(), y*y), reciprocals, cut, bins)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--screen', required=True, type=Path)
    p.add_argument('--zeros', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--bits', type=int, default=128)
    p.add_argument('--bins', type=int, default=64)
    args = p.parse_args()
    if not __debug__ or args.bits < 96 or args.bins < 1:
        raise ValueError('Use enabled assertions, at least 96 bits and at least one kernel interval')
    ctx.prec = args.bits
    zeros, cut = certified_zeros(args.zeros)
    reciprocals = sum((1/g for g in zeros), arb(0))
    targets = json.loads(args.screen.read_text())['product_cases']
    with args.output.open('w', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(('z','x','y','required','lower','upper','excluded'))
        excluded = 0
        for z, x, y, v in targets:
            lo, hi = pi_interval(y, zeros, reciprocals, cut, args.bins)
            assert lo <= hi
            miss = v < lo or hi < v
            excluded += miss
            writer.writerow((z, x, y, v, lo, hi, int(miss)))
    print(f'{excluded} of {len(targets)} candidate triples excluded by the explicit formula.')


if __name__ == '__main__':
    main()
