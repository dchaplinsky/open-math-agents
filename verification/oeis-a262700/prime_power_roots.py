"""Test prime-power roots of pi(x^4) pi(y^4) = z^4 with certified count intervals."""
import argparse
from bisect import bisect_left, bisect_right
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path
import subprocess

from flint import arb, ctx, fmpz

from audit import enclosure
from screen import count_bounds, read_prefix

JOHNSTON_LIMIT = 2169 * 10**22


def root_powers(p, limit):
    """The pairs (k, p^k) with k positive and p^k at most the limit."""
    k, power = 1, p
    while power <= limit:
        yield k, power
        k += 1
        power *= p


@lru_cache(maxsize=None)
def trial_base(n):
    """Prime base of a prime power, by trial division, or zero."""
    if n < 2:
        return 0
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return p if n == 1 else 0
    return n


def flint_base(n):
    if n < 2:
        return 0
    value = fmpz(n)
    if value.is_prime():
        return n
    if value.is_perfect_power():
        factors = value.factor()
        if len(factors) == 1:
            p, exponent = factors[0]
            if not p.is_prime() or p**exponent != value:
                raise ArithmeticError('Invalid prime-power factorization')
            return int(p)
    return 0


def make_bounds(prefix, confirm):
    # The confirmation pass stores the complete input table separately.
    @lru_cache(maxsize=16_384 if confirm else None)
    def bounds(y):
        if y < 2:
            return 0, 0
        if y < len(prefix) + 2:
            count = prefix[y - 2]
            return count, count
        n = y**4
        if n <= JOHNSTON_LIMIT:
            return enclosure(y) if confirm else count_bounds(y)
        value = arb(n)
        log_n = value.log()
        # Fiori, Kadiri and Swidinsky, Corollary 24, Table 7, fourth row.
        # Their normalized bound log(n)^2 / sqrt(n) gives this absolute error.
        center = log_n.ei() if confirm else value.li()
        if 1 <= log_n <= arb(706) / 10:
            error = (value.sqrt() if confirm else arb(y*y)) * log_n
        elif log_n >= 70:
            # Corollary 8 and Table 4 at log(x1) = 70 give 2.3427e-12.
            error = 3 * value / (10**12 * log_n)
        else:
            raise ValueError('Input outside the certified prime-count range')
        lo = (center - error - 2).lower().ceil().unique_fmpz()
        hi = (center + error + 2).upper().floor().unique_fmpz()
        if lo is None or hi is None:
            raise ArithmeticError('Could not round the count interval')
        return int(lo), int(hi)
    return bounds


def partner_gap(target, bounds):
    """Certify the last tested input below and the first tested input above the target."""
    limit = 2
    while bounds(limit)[0] <= target:
        limit *= 2

    def transition(predicate):
        left, right = 1, limit
        while right - left > 1:
            mid = (left + right) // 2
            if predicate(bounds(mid)):
                right = mid
            else:
                left = mid
        return left, right

    below, _ = transition(lambda pair: pair[1] >= target)
    _, above = transition(lambda pair: pair[0] > target)
    upper_below = bounds(below)[1]
    lower_above = bounds(above)[0]
    if not (below < above and upper_below < target < lower_above):
        raise ArithmeticError('Prime-count transition failed its endpoint tests')
    return below, upper_below, above, lower_above


def screen_prime_powers(limit, prefix, confirm, unequal_only=False):
    if not 1 <= limit < prefix[-1]:
        raise ValueError('The exact prefix must pass the root limit')
    bounds = make_bounds(prefix, confirm)
    base = trial_base if confirm else flint_base
    # Every tested exponent a >= 2 satisfies a < 2k, so p^2 <= p^k <= Z.
    smaller_powers = {}
    for p in range(2, isqrt(limit) + 1):
        if base(p) != p:
            continue
        k_max = max(k for k, _ in root_powers(p, limit))
        degrees = range(2, 2*k_max) if unequal_only else range(3, 2*k_max, 2)
        for a in degrees:
            smaller_powers[p**a] = (p, a)
    targets = sorted(smaller_powers)
    smaller_inputs = [(x, count, 1) for x, count in enumerate(prefix, 2)
                  if count <= limit and base(count) == count]
    squares = []
    if unequal_only and not confirm:
        # Only the powers in the list can occur on the smaller side. Certified
        # endpoints remove everything outside the short interval around each power.
        for value, (p, a) in smaller_powers.items():
            below, _, above, _ = partner_gap(value, bounds)
            for candidate in range(below + 1, above):
                lo, hi = bounds(candidate)
                if lo <= value <= hi:
                    smaller_inputs.append((candidate, p, a))
        _, _, x, stop_lower = partner_gap(limit**2, bounds)
    else:
        lower, upper = [0, 0], [0, 0]
        x = 2
        while True:
            lo, hi = bounds(x)
            if not upper[-1] < lo <= hi:
                raise ArithmeticError(f'Adjacent small-input enclosures overlap at {x}')
            lower.append(lo)
            upper.append(hi)
            if lo > limit**2:
                break
            if not unequal_only:
                for m in range(isqrt(lo - 1) + 1, min(isqrt(hi), limit) + 1):
                    if base(m):
                        squares.append((x, m))
            if not confirm:
                for target in targets[bisect_left(targets, lo):bisect_right(targets, hi)]:
                    smaller_inputs.append((x, *smaller_powers[target]))
            x += 1
        if confirm:
            # Invert the disjoint count intervals for each power instead of scanning powers per input.
            for value, (p, a) in smaller_powers.items():
                index = bisect_left(upper, value)
                if index < len(lower) and lower[index] <= value:
                    smaller_inputs.append((index, p, a))
        stop_lower = lower[-1]

    partners = []
    for x_small, p, a in sorted(smaller_inputs):
        for k, z in root_powers(p, limit):
            if a >= 2*k:
                continue
            target = p**(4*k - a)
            below, at_below, above, at_above = partner_gap(target, bounds)
            partners.append(dict(z=z, p=p, k=k, a=a, x=x_small, target=target,
                                 below=below, upper_at_below=at_below,
                                 above=above, lower_at_above=at_above))
    report = dict(root_limit=limit, first_excluded_small_input=x, lower_at_stop=stop_lower)
    if unequal_only:
        report.update(higher_powers_tested=len(smaller_powers), smaller_inputs=sorted(smaller_inputs))
    else:
        report.update(odd_powers_tested=len(smaller_powers), odd_inputs=sorted(smaller_inputs))
    report['partners'] = sorted(partners, key=lambda row: (row['z'], row['a'], row['x']))
    return report, squares, bounds


def check_tabulated_endpoints(partners):
    """Recheck the large partner endpoints with Table 4 and the integral from 2."""
    checked = 0
    with ctx.workprec(256):
        li_two = arb(2).li()
        for row in partners:
            for side in ('below', 'above'):
                n = arb(row[side]**4)
                log_n = n.log()
                if not log_n >= 58:
                    continue
                # Corollary 8, rows log(x1) = 58 and 70 in FKS Table 4.
                epsilon = arb(23427)/10**16 if log_n >= 70 else arb(29380)/10**15
                error = epsilon*n/log_n
                center = log_n.ei() - li_two
                strict = center + error < row['target'] if side == 'below' else center - error > row['target']
                if not strict:
                    raise ArithmeticError(f"Alternative bound did not separate the {side} endpoint at {row['z']}")
                checked += 1
    return checked


def read_exact(folder):
    with (folder / 'diagonal-exact.csv').open(newline='') as source:
        inherited = {}
        for row in csv.DictReader(source):
            value = int(row['gourdon'])
            if value != int(row['deleglise_rivat']):
                raise ArithmeticError('Inherited exact counts disagree')
            inherited[int(row['y'])] = value
    return inherited


def check(args):
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    bits = args.bits if args.bits is not None else max(128, 4*args.limit.bit_length() + 16)
    if bits < 96:
        raise ValueError('Use at least 96 bits')
    ctx.prec = bits
    prefix = read_prefix(args.folder / 'prefix.csv')
    report, squares, bounds = screen_prime_powers(args.limit, prefix, args.confirm, args.unequal_only)
    unresolved = [r for r in report['partners'] if r['above'] != r['below']+1]
    if args.confirm and not unresolved:
        checked = check_tabulated_endpoints(report['partners'])
        print(f'Confirmed {checked} large endpoint inequalities with FKS Table 4.')
    if args.unequal_only:
        report['unresolved_unequal_partners'] = unresolved
        args.output.write_text(json.dumps(report, indent=2) + '\n')
        print(f'{len(unresolved)} unresolved unequal-count partners through root {args.limit:,}.')
        return
    if args.ledger is None:
        raise ValueError('The full square check requires the exact-count ledger')
    inherited = read_exact(args.folder)
    wanted = {y for y, _ in squares if y >= len(prefix) + 2 and y not in inherited}
    with args.ledger.open(newline='') as source:
        exact = {}
        for row in csv.DictReader(source):
            y, count = int(row['y']), int(row['gourdon_9_1'])
            if y in exact:
                raise ValueError('Duplicate exact count')
            alternate = row.get('deleglise_rivat_7_10')
            if alternate and int(alternate) != count:
                raise ArithmeticError(f'The two exact algorithms disagree at {y}')
            exact[y] = count
    if set(exact) != wanted:
        raise ValueError('The exact-count ledger does not cover precisely the new candidate inputs')
    if args.primecount:
        def recount(y):
            output = subprocess.check_output(
                [args.primecount, str(y**4), '--gourdon', '--threads=1'], text=True)
            if int(output) != exact[y]:
                raise ArithmeticError(f'Exact count disagrees at input {y}')
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(recount, sorted(wanted)))
    counts = {**dict(enumerate(prefix, 2)), **inherited, **exact}
    square_hits = []
    for y, m in squares:
        lo, hi = bounds(y)
        if not lo <= counts[y] <= hi:
            raise ArithmeticError(f'Exact count fell outside its enclosure at {y}')
        if counts[y] == m*m:
            square_hits.append([y, m])
    report.update(square_candidates=len(squares), new_exact_counts=len(exact),
                  square_hits=square_hits,
                  unresolved_odd_partners=unresolved)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(f"{len(square_hits)} square hits and {len(report['unresolved_odd_partners'])} "
          f"unresolved odd-exponent partners through root {args.limit:,}.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--limit', type=int, default=100_000_000)
    parser.add_argument('--bits', type=int, help='Arb precision, by default at least 128 bits with guard bits for the largest count.')
    parser.add_argument('--confirm', action='store_true', help='Use trial division and invert the count intervals.')
    parser.add_argument('--ledger', type=Path, help='Exact counts for the full square check.')
    parser.add_argument('--unequal-only', action='store_true', help='Test all unequal-count products, omitting the diagonal.')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--primecount', help='Optionally recompute every new exact count.')
    parser.add_argument('--workers', type=int, default=1)
    check(parser.parse_args())
