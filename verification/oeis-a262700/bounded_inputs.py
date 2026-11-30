"""Certify the perfect-power-product conjecture for bounded inputs at every exponent."""
import argparse
from bisect import bisect_left, bisect_right
import csv
from functools import lru_cache
from hashlib import sha256
from io import StringIO
import json
from math import isqrt
from pathlib import Path

from flint import arb, ctx

SIEVE_MAX = 4_000_000
BUTHE_MAX = 10**19
JOHNSTON_MAX = 2169 * 10**22


def primes_up_to(limit):
    sieve = bytearray([1]) * (limit+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [n for n in range(2, limit+1) if sieve[n]]


@lru_cache(maxsize=None)
def log_base(b):
    return arb(b).log()


def log_ratio_dusart(b, exponents):
    # Theorem 6.9 (6.7), applied only above 2.169e25. Encloses log(pi(b^d)/b^d).
    inv = 1/(exponents*log_base(b))
    lower = inv*(1+inv+2*inv**2)
    upper = inv*(1+inv+(arb(2334)/1000)*inv**2)
    return lower.union(upper).log()


@lru_cache(maxsize=None)
def individual_factor(b, d):
    # No integer larger than the Johnston range is required here.
    if b**min(d,86) > JOHNSTON_MAX:
        return b*(log_ratio_dusart(b, arb(d))/d).exp()
    n = b**d
    if n <= SIEVE_MAX:
        return arb(bisect_right(PRIMES,n)).root(d)
    a = arb(n)
    ell = a.log()
    li = a.li()
    if n <= BUTHE_MAX:
        error = a.sqrt()/ell * (arb(195)/100 + arb(39)/(10*ell) + arb(195)/(10*ell**2))
        interval = (li-error-2).union(li+2)
    else:
        error = a.sqrt()*ell/(8*arb.pi())
        interval = (li-error-2).union(li+error+2)
    return interval.root(d)


def integer_range(ball):
    return int(ball.lower().ceil().unique_fmpz()), int(ball.upper().floor().unique_fmpz())


@lru_cache(maxsize=None)
def quotient_sieve(n):
    """Exact prime count at n using the sieve on the distinct floor quotients n//j."""
    values = []
    j = 1
    while j <= n:
        q = n//j
        values.append(q)
        j = n//q+1
    totals = {q:q-1 for q in values}
    for p in range(2,isqrt(n)+1):
        if totals[p] == totals[p-1]:
            continue
        before = totals[p-1]
        for q in values:
            if q < p*p:
                break
            totals[q] -= totals[q//p]-before
    return totals[n]


def tight_count(b,d):
    n = b**d
    if n <= 25_000_000_000:
        return arb(quotient_sieve(n))
    if n <= JOHNSTON_MAX:
        return individual_factor(b,d)**d
    # Axler, Integers 24 (2024), Theorems 2 and 3. The coefficients are rounded outward.
    L = d*log_base(b)
    w = 1/L
    def denominator(coefficients):
        tail = arb(0)
        for c in reversed(coefficients):
            tail = w*(arb(c)/1000+tail)
        return L-1-w*(1+tail)
    lower_denom = denominator((2975,13024,70951,460634,3444000))
    upper_denom = denominator((3025,12976,71049,461365,4332000))
    if not (0 < upper_denom and upper_denom < lower_denom):
        raise ArithmeticError('Invalid Axler interval')
    return arb(n)/lower_denom.union(upper_denom)


def tight_obstruction(x,y,d,z):
    target = z**d
    px, py = tight_count(x,d), tight_count(y,d)
    lo, hi = integer_range(px*py)
    if not lo <= target <= hi:
        return True
    return not possible_count_divisor(x,y,d,z,px,py)


def possible_count_divisor(x, y, d, z, px=None, py=None):
    # A count must divide z^d and the complementary quotient must lie in the other interval.
    target = z**d
    low_x, high_x = integer_range(individual_factor(x,d)**d if px is None else px)
    low_y, high_y = integer_range(individual_factor(y,d)**d if py is None else py)
    left = max(low_x, (target+high_y-1)//high_y)
    right = min(high_x, target//low_y)
    if left > right:
        return False
    rest = z
    powers = []
    for p in range(2, isqrt(z)+1):
        exponent = 0
        while rest % p == 0:
            rest //= p
            exponent += 1
        if exponent:
            powers.append([p**k for k in range(d*exponent+1)])
    if rest > 1:
        powers.append([rest**k for k in range(d+1)])
    suffix = [1]*(len(powers)+1)
    for i in reversed(range(len(powers))):
        suffix[i] = suffix[i+1]*powers[i][-1]

    def visit(i, product):
        if i == len(powers):
            return left <= product <= right
        others = product*suffix[i+1]
        first = bisect_left(powers[i], (left+others-1)//others)
        last = bisect_right(powers[i], right//product)
        if i+1 == len(powers):
            return first < last
        return any(visit(i+1, product*powers[i][k]) for k in range(first,last))

    return visit(0,1)


def search_pair(x, y, band_divisor, *, max_root=None, stop=None):
    a = x*y
    cutoff = int((16*a*arb(2*a).log()).upper().ceil().unique_fmpz())
    if stop is not None:
        cutoff = min(cutoff,stop)
    first_large = 3
    while x**first_large <= JOHNSTON_MAX:
        first_large += 1
    unresolved = []
    checked_blocks = 0

    def inspect(lo, hi):
        nonlocal checked_blocks
        if lo > hi:
            return
        checked_blocks += 1
        if lo == hi:
            interval = individual_factor(x,lo) * individual_factor(y,lo)
        else:
            ds = arb(lo).union(arb(hi))
            # Evaluating over an entire real interval covers every integer exponent in it.
            interval = a*((log_ratio_dusart(x,ds)+log_ratio_dusart(y,ds))/ds).exp()
        left, right = integer_range(interval)
        if max_root is not None:
            right = min(right,max_root)
        if left > right:
            return
        if lo == hi:
            unresolved.extend((x,y,lo,z) for z in range(left,right+1))
        else:
            middle = (lo+hi)//2
            inspect(lo,middle)
            inspect(middle+1,hi)

    for d in range(3, min(first_large,cutoff)):
        inspect(d,d)
    # Use bands whose endpoint ratio is at most two to avoid interval division across zero.
    start = first_large
    while start < cutoff:
        band_end = min(start+max(1,start//band_divisor)-1,cutoff-1)
        inspect(start,band_end)
        start = band_end+1
    return cutoff-3, checked_blocks, unresolved


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-base', type=int, default=20)
    p.add_argument('--bits', type=int, default=128)
    p.add_argument('--band-divisor', type=int, default=1,
                   help='Group up to this fraction of the first exponent in each band.')
    p.add_argument('--ledger', type=Path, help='Write every candidate that required a divisor or refined test.')
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    if args.bits < 96 or args.max_base < 2 or args.band_divisor < 1:
        raise ValueError('Use at least 96 bits, a base bound ≥ 2, and a positive band divisor.')
    ctx.prec = args.bits
    global PRIMES
    PRIMES = primes_up_to(SIEVE_MAX)
    survivors = []
    divisor_exclusions = []
    refined_exclusions = []
    boxes = tested = pairs = 0
    for y in range(2,args.max_base+1):
        for x in range(2,y+1):
            count, blocks, unresolved = search_pair(x,y,args.band_divisor)
            for candidate in unresolved:
                if not possible_count_divisor(*candidate):
                    divisor_exclusions.append(candidate)
                elif tight_obstruction(*candidate):
                    refined_exclusions.append(candidate)
                else:
                    survivors.append(candidate)
            tested += count
            boxes += blocks
            pairs += 1
    records = [(x,y,d,z,method) for method, group in (
        ('divisors',divisor_exclusions), ('refinement',refined_exclusions), ('unresolved',survivors))
        for x,y,d,z in group]
    ledger = StringIO(newline='')
    writer = csv.writer(ledger, lineterminator='\n')
    writer.writerow(('x','y','exponent','z','result'))
    writer.writerows(sorted(records))
    ledger_bytes = ledger.getvalue().encode('ascii')
    if args.ledger:
        args.ledger.write_bytes(ledger_bytes)
    result = dict(max_base=args.max_base, unordered_base_pairs=pairs,
                  exponents_below_cutoffs=tested, interval_evaluations=boxes,
                  precision_bits=args.bits, band_divisor=args.band_divisor,
                  excluded_by_divisor=len(divisor_exclusions),
                  excluded_by_refinement=len(refined_exclusions),
                  candidate_ledger_sha256=sha256(ledger_bytes).hexdigest(),
                  unresolved=survivors)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(f'{pairs} base pairs, {tested} exponents below the cutoffs, {len(survivors)} candidates.')


if __name__ == '__main__':
    main()
