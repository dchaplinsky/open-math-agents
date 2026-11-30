"""Verify the quartic exclusions on perfect-power inputs and around ten billion."""

import argparse
import csv
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess

from flint import arb, ctx

from audit import enclosure
from screen import count_bounds, read_prefix


BASE = Path(__file__).resolve().parent
OLD = 22_002
THROUGH = 22_029
POWER_LIMIT = 65_536
NEW_LEDGER = 'diagonal-polynomial-inputs.csv'
# A007053 at indices 68, 72, ..., 92, extending the perfect-power test above.
TWO_COUNTS = (6400771597544937806, 96601075195075186855, 1462626667154509638735,
              22209558889635384205844, 338124238545210097236684,
              5159830247726102115466054, 78908656317357166866404346)


def perfect_powers(limit):
    powers = set()
    for base in range(2, isqrt(limit)+1):
        x = base**2
        while x <= limit:
            powers.add(x)
            x *= base
    # An integer is a perfect power iff its prime exponents have a common divisor > 1.
    remaining = list(range(limit+1))
    exponent_gcd = [0]*(limit+1)
    for p in range(2, limit+1):
        if remaining[p] != p:
            continue
        for n in range(p, limit+1, p):
            exponent = 0
            while remaining[n] % p == 0:
                remaining[n] //= p
                exponent += 1
            exponent_gcd[n] = gcd(exponent_gcd[n], exponent)
    if powers != {x for x in range(2, limit+1) if exponent_gcd[x] >= 2}:
        raise ArithmeticError('The two perfect-power enumerations disagree')
    return powers


def archived_counts():
    counts = dict(enumerate(read_prefix(BASE/'prefix.csv'), 2))
    files = [('diagonal-exact.csv', 'y', 'gourdon'), ('diagonal-grid.csv', 'x', 'pi_x4'),
             ('diagonal-class-fill.csv', 'x', 'pi_x4')]
    for name in ('band', 'class-extension', 'bit-extension', 'parity-extension',
                 'window-extension', 'targeted'):
        files.append((f'diagonal-{name}.csv', 'x', 'gourdon_9_1'))
    for name, key, value in files:
        with (BASE/name).open(newline='') as stream:
            for row in csv.DictReader(stream):
                x, n = int(row[key]), int(row[value])
                if counts.setdefault(x, n) != n:
                    raise ArithmeticError(f'The existing ledgers disagree at {x}')
    return counts


def local_root_interval(x):
    """Roots which can occur only at x by monotonicity of prime counting."""
    lo_n, hi_n = arb((x-1)**4), arb((x+1)**4)
    upper = lo_n.li() + lo_n.sqrt()*lo_n.log()/(8*arb.pi())
    lower = hi_n.log().ei() - hi_n.sqrt()*hi_n.log()/(8*arb.pi())
    first = isqrt(int(upper.upper().floor().unique_fmpz())) + 1
    last = isqrt(int(lower.lower().ceil().unique_fmpz())-1)
    return first, last


def verify(bits, gourdon=None, deleglise_rivat=None, powers_of_two_table=None):
    ctx.prec = bits
    powers = perfect_powers(POWER_LIMIT)
    archived = archived_counts()
    with (BASE/NEW_LEDGER).open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    ledger = {int(row['x']): row for row in rows}
    if len(ledger) != len(rows):
        raise ArithmeticError('A direct-count input was recorded twice')
    cases = {}
    checked = set()
    old_candidates = power_candidates = power_roots = 0
    inputs = set(range(2, THROUGH+1)) | powers
    for x in sorted(inputs):
        if x < 8:
            if isqrt(archived[x])**2 == archived[x]:
                raise ArithmeticError(f'Small square count at {x}')
            continue
        lo, hi = count_bounds(x)
        if (lo, hi) != enclosure(x):
            raise ArithmeticError(f'Analytic intervals disagree at {x}')
        first, last = isqrt(lo-1)+1, isqrt(hi)
        if first > last:
            continue
        if x <= OLD:
            old_candidates += 1
            n = archived[x]
        else:
            row = ledger[x]
            n = int(row['gourdon_9_1'])
            if x in powers:
                power_candidates += 1
                power_roots += last-first+1
            if (first, last) != (int(row['first_root']), int(row['last_root'])):
                raise ArithmeticError(f'Candidate roots differ at {x}')
            cases[x] = min(n-isqrt(n)**2, (isqrt(n)+1)**2-n)
            if row['deleglise_rivat_7_10']:
                if int(row['deleglise_rivat_7_10']) != n:
                    raise ArithmeticError(f'The two direct counts differ at {x}')
                checked.add(x)
            for binary, flag in ((gourdon, '--gourdon'), (deleglise_rivat, '--deleglise-rivat')):
                if binary and int(subprocess.check_output([binary, str(x**4), flag, '--threads=1'])) != n:
                    raise ArithmeticError(f'{flag} disagrees with the ledger at {x}')
        if not lo <= n <= hi or isqrt(n)**2 == n or archived.get(x, n) != n:
            raise ArithmeticError(f'Prime count failed at {x}')
    closest = sorted(cases, key=cases.get)[:5]
    required = {min(cases), max(cases), min(powers & cases.keys()), *closest}
    required.update(x for x in cases if x <= THROUGH)
    if cases.keys() != ledger.keys() or not required <= checked:
        raise ArithmeticError('The direct counts or independent checks are incomplete')
    root_cutoff = isqrt(enclosure(THROUGH+1)[0]-1)
    if (len(powers), len(powers-set(range(2, OLD+1))), old_candidates,
            power_candidates, power_roots, len(cases), root_cutoff) != (298,119,3711,38,258,41,77739924):
        raise ArithmeticError('The coverage has changed')

    # On a block starting at a the count is at least pi(a^4) and the cube is at most b^3.
    translation = 6_032_804_317_381_363
    blocks = ((22_030, 22_030, 6_043_495_936_808_364),
              (22_031, 22_249, 6_044_565_151_968_045),
              (22_250, 32_767, 6_282_135_348_863_584))
    for a, b, lower in blocks:
        if not (count_bounds(a)[0] == enclosure(a)[0] == lower and lower > b**3 + translation):
            raise ArithmeticError(f'The translated-cube bound failed on [{a}, {b}]')

    if any(isqrt(n)**2 == n for n in TWO_COUNTS):
        raise ArithmeticError('Square count at a tabulated power of two')
    if powers_of_two_table:
        table = dict(tuple(map(int, line.split())) for line in powers_of_two_table.read_text().splitlines()
                     if line.strip() and not line.startswith('#'))
        if tuple(table[k] for k in range(68,93,4)) != TWO_COUNTS or any(
                isqrt(table[k])**2 == table[k] for k in range(4,93,4)):
            raise ArithmeticError('The published binary prime-count table disagrees')

    first, last = local_root_interval(10**10)
    certificate = json.loads((BASE/'triangular-window.json').read_text())
    roots = {tuple(run['result']['roots']) for run in certificate.values()}
    if len(roots) != 1:
        raise ArithmeticError('The two central calculations disagree')
    lower, upper = roots.pop()
    excluded = last-first+1 - (upper-lower+1)
    if not first <= lower <= upper <= last or (first,last,excluded) != (
            10477543292508929310,10477543296653932255,4145002920):
        raise ArithmeticError('The isolated ten-billion root interval has changed')
    return {'perfect_powers':len(powers), 'new_direct_counts':len(cases),
            'independent_counts':len(checked), 'excluded_root_through':root_cutoff,
            'closest_new_input':closest[0], 'distance_to_square':cases[closest[0]],
            'excluded_roots_near_ten_billion':excluded, 'excluded_cube_translation_through':translation}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=(128,192,256), default=192)
    parser.add_argument('--gourdon', help='recompute all new counts with this primecount binary')
    parser.add_argument('--deleglise-rivat', help='recompute all new counts with this primecount binary')
    parser.add_argument('--powers-of-two-table', type=Path, help='cross-check a local OEIS b007053.txt')
    args = parser.parse_args()
    print(json.dumps(verify(args.bits,args.gourdon,args.deleglise_rivat,args.powers_of_two_table),indent=2))
