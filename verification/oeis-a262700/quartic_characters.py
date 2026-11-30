"""Verify the finite quadratic-character certificates for prime counts at fourth powers."""
import argparse
from collections import defaultdict
import csv
from functools import reduce
from heapq import heapify, heappop, heappush
from math import isqrt, lcm, prod
from operator import xor
from pathlib import Path
import subprocess

from flint import fmpz, ctx

from audit import enclosure
from diagonal_grid import STEP, check_archive, load_sieve
from screen import count_bounds, read_prefix


BASE = Path(__file__).resolve().parent
LIMIT = 17_783
MODULUS = 207_551_310_397_200
CORE_ASSIGNMENTS = 9_625_167_105_419_456_431_433_491_859_984_316


def read_counts(archive, sieve, oeis):
    counts = dict(enumerate(read_prefix(BASE/'prefix.csv'), 2))

    def insert(x, value):
        if counts.setdefault(x, value) != value:
            raise ValueError(f'Conflicting prime counts for input {x}')

    for path, key, field in [('diagonal-exact.csv', 'y', 'gourdon'),
                             ('diagonal-band.csv', 'x', 'gourdon_9_1'),
                             ('diagonal-grid.csv', 'x', 'pi_x4'),
                             ('diagonal-direct.csv', 'x', 'gourdon_9_1')]:
        with (BASE/path).open(newline='') as stream:
            for row in csv.DictReader(stream):
                insert(int(row[key]), int(row[field]))

    endpoints = {}
    seen = set()
    with (BASE/'diagonal-class-fill.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            x, k, anchor, difference, value = (int(row[c]) for c in
                ('x', 'anchor_block', 'anchor_count', 'local_difference', 'pi_x4'))
            n = x**4
            if (x in seen or x in counts or k != (n+STEP//2)//STEP or
                    endpoints.setdefault(k, anchor) != anchor or anchor+difference != value):
                raise ValueError(f'Invalid supplementary record at {x}')
            a = k*STEP
            if not min(0, n-a) <= difference <= max(0, n-a):
                raise ValueError(f'Invalid sieve direction or distance at {x}')
            lo, hi = enclosure(x)
            if (lo, hi) != count_bounds(x) or not lo <= value <= hi:
                raise ValueError(f'Prime count outside the two analytic bounds at {x}')
            if sieve:
                local = sieve(a+1, n) if a<n else -sieve(n+1,a) if n<a else 0
                if local != difference:
                    raise ValueError(f'Local segment differs at {x}')
            seen.add(x)
            insert(x, value)
    if len(seen) != 6388 or set(counts) != set(range(2, LIMIT+1)):
        raise ValueError('The ledger does not cover every required input')
    if archive:
        check_archive(archive, endpoints)
    if oeis:
        with oeis.open() as stream:
            reference = dict(tuple(map(int, line.split())) for s in stream
                             if (line := s.strip()) and not line.startswith('#'))
        if (set(reference) != set(range(10_001)) or
                any(reference[x] != counts[x] for x in range(2, 10_001))):
            raise ValueError('The A380331 table differs from the computed counts')
    return counts


def square_classes(counts):
    representatives = {}
    primes = set()
    for x, n in sorted(counts.items()):
        factors = [(int(p), int(e)) for p,e in fmpz(n).factor()]
        if any(e<1 for _,e in factors) or prod(p**e for p,e in factors) != n:
            raise ValueError(f'Invalid factorization at {x}')
        primes.update(p for p,_ in factors)
        odd = tuple(sorted(p for p,e in factors if e%2))
        if not odd:
            raise ValueError(f'Actual square at input {x}')
        representatives.setdefault(odd, x)
    if not all(fmpz(p).is_prime() for p in primes):
        raise ValueError('Composite base in a factorization')
    return {x: factors for factors,x in representatives.items()}


def sign_certificate(rows):
    incident = defaultdict(set)
    for x, factors in rows.items():
        for p in factors:
            incident[p].add(x)
    queue = [p for p, edges in incident.items() if len(edges)<4]
    heapify(queue)
    remaining = set(rows)
    removed = []
    while queue:
        p = heappop(queue)
        if not incident[p]:
            continue
        edges = sorted(incident[p])
        removed.append((p, edges))
        remaining.difference_update(edges)
        for x in edges:
            for r in rows[x]:
                incident[r].remove(x)
                if len(incident[r]) == 3:
                    heappush(queue, r)
    if remaining:
        raise ValueError(f'{len(remaining)} constraints require further assignments')
    labels = {}
    for p, edges in reversed(removed):
        forbidden = {reduce(xor, (labels.get(r, 0) for r in rows[x] if r!=p), 0) for x in edges}
        labels[p] = next(k for k in range(4) if k not in forbidden)
    if any(reduce(xor, (labels.get(p, 0) for p in row), 0) == 0 for row in rows.values()):
        raise ValueError('A square class passes both assigned sign tests')
    return labels


def relations(rows):
    pivots, dependencies = {}, []
    for x, factors in rows.items():
        vector = set(factors)
        combination = {x}
        while vector:
            pivot = max(vector)
            if pivot not in pivots:
                pivots[pivot] = vector, combination
                break
            earlier, labels = pivots[pivot]
            vector = vector ^ earlier
            combination = combination ^ labels
        else:
            dependencies.append(combination)
    for relation in dependencies:
        parity = reduce(set.symmetric_difference, (set(rows[x]) for x in relation), set())
        if parity:
            raise ValueError('A claimed square-class dependency has odd prime exponents')
    if len(pivots)+len(dependencies) != len(rows):
        raise ValueError('Rank and nullity disagree')
    return len(pivots), dependencies


def exact_density(dependencies):
    support = sorted(set.union(*dependencies))
    index = {x:i for i,x in enumerate(support)}
    words = [0]
    for relation in dependencies:
        mask = sum(1<<index[x] for x in relation)
        words += [word^mask for word in words]
    if len(set(words)) != len(words):
        raise ValueError('Dependent relations in the dual basis')
    size = len(support)
    bins = [0]*(size+1)
    for i, a in enumerate(words):
        bins[a.bit_count()] += 1
        for b in words[:i]:
            bins[(a|b).bit_count()] += 2
    if sum(bins) != len(words)**2:
        raise ValueError('The union histogram is incomplete')
    numerator = sum(total*3**(size-j)*(-1)**j for j,total in enumerate(bins))
    count, remainder = divmod(numerator, 4**len(dependencies))
    if remainder or count != CORE_ASSIGNMENTS:
        raise ValueError('Unexpected number of nonzero assignments')
    return count


def square_mod_power(n, p, e):
    valuation = 0
    while valuation < e and n%p == 0:
        n //= p
        valuation += 1
    if valuation == e:
        return True
    if valuation%2:
        return False
    if p == 2:
        return n % (2**min(3,e-valuation)) == 1
    return pow(n, (p-1)//2, p) == 1


def smallest_divisor(counts):
    base = lcm(*range(1,48))
    factors = [(int(p),int(e)) for p,e in fmpz(base).factor()]
    values = [counts[x] for x in range(2,LIMIT+1)]
    full = (1<<len(values))-1
    masks = {}
    for p,exponent in factors:
        for e in range(1,exponent+1):
            packed = bytearray((len(values)+7)//8)
            for i,n in enumerate(values):
                if square_mod_power(n,p,e):
                    packed[i//8] |= 1<<(i%8)
            masks[p,e] = int.from_bytes(packed, 'little')
    suffix = [full]*(len(factors)+1)
    for i in reversed(range(len(factors))):
        suffix[i] = suffix[i+1] & masks[factors[i]]
    if suffix[0]:
        raise ValueError('An input survives the full least common multiple')
    best = base
    def search(i, divisor, survivors):
        nonlocal best
        if divisor >= best:
            return
        if not survivors:
            best = divisor
            return
        if i == len(factors) or survivors & suffix[i]:
            return
        p, exponent = factors[i]
        search(i+1, divisor, survivors)
        for e in range(1,exponent+1):
            search(i+1, divisor*p**e, survivors & masks[p,e])
    search(0,1,full)
    if best != MODULUS or base%best:
        raise ValueError('Unexpected minimal working divisor')
    return best


def extension(algorithms):
    expected = {}
    checkpoints = {18_000, 18_001, 18_100, 18_101}
    for x in range(LIMIT+1, max(checkpoints)+1):
        lo,hi = count_bounds(x)
        if (lo,hi) != enclosure(x):
            raise ValueError(f'Disagreeing finite analytic bounds at {x}')
        m = isqrt(hi)
        if (m-1)**2 >= lo:
            raise ValueError(f'Multiple candidate squares at {x}')
        if lo <= m**2 or x in checkpoints:
            expected[x] = str(m) if lo <= m**2 else ''
    values = {}
    with (BASE/'diagonal-class-extension.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            x = int(row['x'])
            v = int(row['gourdon_9_1'])
            lo,hi = enclosure(x)
            if (x in values or expected.get(x) != row['candidate_root'] or not lo <= v <= hi
                    or int(row['deleglise_rivat_7_10']) != v or isqrt(v)**2 == v):
                raise ValueError(f'Invalid exact extension count at {x}')
            for binary,flag in algorithms:
                if binary:
                    output = subprocess.check_output([binary,str(x**4),flag,'--threads=1'],text=True)
                    if int(output) != v:
                        raise ValueError(f'{flag} count differs at {x}')
            values[x] = v
    if values.keys() != expected.keys():
        raise ValueError('Incomplete extension')
    for x in range(18_102, 18_106):
        lo, hi = count_bounds(x)
        if (lo, hi) != enclosure(x):
            raise ValueError(f'Boundary enclosures differ at {x}')
        m = isqrt(hi)
        if (lo <= m*m) != (x == 18_105) or (m-1)**2 >= lo:
            raise ValueError(f'Unexpected boundary candidate at {x}')
    return 18_104, m-1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='decode Kulsha pi.zip to check the new endpoints')
    parser.add_argument('--sieve-library', type=Path, help='re-sieve the supplementary intervals')
    parser.add_argument('--oeis', type=Path, help='check the independently published b380331.txt')
    parser.add_argument('--exact-density', action='store_true', help='enumerate the dual codeword pairs')
    parser.add_argument('--gourdon', help='recompute the direct extension counts')
    parser.add_argument('--deleglise-rivat', help='recompute the direct extension counts')
    args = parser.parse_args()
    ctx.prec = 192
    counts = read_counts(args.archive, load_sieve(args.sieve_library), args.oeis)
    rows = square_classes(counts)
    sign_certificate(rows)
    rank, dependencies = relations(rows)
    support = set.union(*dependencies)
    if (len(rows),rank,len(support)) != (17_780,17_766,89):
        raise ValueError('Unexpected square-class dimensions')
    print(f'{len(counts):,} counts, {len(rows):,} distinct square classes, rank {rank:,}.')
    if args.exact_density:
        print(f'{exact_density(dependencies):,} nonzero sign assignments on the dependent part.')
    print(f'Smallest working divisor of lcm(1,...,47) is {smallest_divisor(counts):,}.')
    last, root = extension([(args.gourdon, '--gourdon'), (args.deleglise_rivat, '--deleglise-rivat')])
    print(f'No input through {last:,} and no root through {root:,}.')


if __name__ == '__main__':
    main()
