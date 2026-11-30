"""Test all positive roots up to Z for arbitrary inputs and exponents at least three."""
import argparse
import csv
from functools import lru_cache
from hashlib import sha256
from io import StringIO
import json
from math import isqrt
from pathlib import Path
import subprocess

from flint import arb, ctx

import bounded_inputs as bounds


@lru_cache(maxsize=None)
def exponent_stop(a, Z):
    """If a>Z, once (a/Z)^d > 4*d^2*log(a)^2 persists, every later root exceeds Z."""
    if a <= Z:
        return None
    difference = a-Z
    first = max(3, (3*Z+difference-1)//difference)
    log_ratio = (arb(a)/Z).log()
    log_a = bounds.log_base(a)

    def clears(d):
        return d*log_ratio > (4*d*d*log_a*log_a).log()

    high = first
    while not clears(high):
        high *= 2
    low = first-1
    while high-low > 1:
        mid = (low+high)//2
        if clears(mid):
            high = mid
        else:
            low = mid
    return high


@lru_cache(maxsize=None)
def exact_small(n, executable):
    answers = [int(subprocess.check_output([executable,str(n),method,'--threads=1'],text=True))
               for method in ('--gourdon','--deleglise-rivat')]
    if answers[0] != answers[1]:
        raise ArithmeticError(f'Exact counts disagree at {n}')
    return answers[0]


def verify(Z, product_cut, bits, bands, inherited, prefix_file, executable, output, ledger_path):
    if min(Z,bands) < 1 or bits < 96 or product_cut < 4:
        raise ValueError('Invalid search parameters')
    ctx.prec = bits
    if not arb(product_cut)**3 > 36*Z**3*arb(product_cut).log()**2:
        raise ValueError('Product cutoff did not pass the global bound')
    bounds.PRIMES = bounds.primes_up_to(bounds.SIEVE_MAX)
    prior = json.loads(inherited.read_text())
    if prior['max_base'] != 100 or prior['unresolved'] or prior['candidate_ledger_sha256'] != (
            'f9547021e7d7bdb59190f53c2698e400803087b2d3e7ae58fd950e17c7b12230'):
        raise ValueError('Incompatible bounded-input certificate')
    prior_ledger = inherited.with_name('bounded-input-candidates.csv')
    if sha256(prior_ledger.read_bytes()).hexdigest() != prior['candidate_ledger_sha256']:
        raise ValueError('Bounded-input ledger digest differs')
    if sha256(prefix_file.read_bytes()).hexdigest() != '1c9dc8260292208236a4ffda1a3ca74184b9baa3e7d4a33adfa7035e60d3a108':
        raise ValueError('Quartic prime-count table digest differs')
    with prefix_file.open(newline='') as stream:
        quartic = {int(r['x']):int(r['pi(x^4)']) for r in csv.DictReader(stream)}
    exact_counts = {}
    records = []
    extras = []
    pairs = inherited_pairs = tested = blocks = 0
    for x in range(2,isqrt(product_cut-1)+1):
        for y in range(x,(product_cut-1)//x+1):
            pairs += 1
            if y <= 100:
                inherited_pairs += 1
                continue
            stop = exponent_stop(x*y,Z)
            if stop == 3:
                continue
            count, nodes, hits = bounds.search_pair(x,y,bands,max_root=Z,stop=stop)
            tested += count
            blocks += nodes
            for row in hits:
                if not bounds.possible_count_divisor(*row):
                    decision = 'divisors'
                elif bounds.tight_obstruction(*row):
                    decision = 'refinement'
                else:
                    _, _, d, z = row
                    if d == 4 and x in quartic and y in quartic:
                        px, py = quartic[x], quartic[y]
                        decision = 'quartic table'
                    elif executable and y**min(d,50) <= 10**15:
                        px, py = exact_small(x**d,executable), exact_small(y**d,executable)
                        decision = 'exact counts'
                        exact_counts.update({x**d:px,y**d:py})
                    else:
                        extras.append(row)
                        records.append((*row,'unresolved'))
                        continue
                    if px*py == z**d:
                        raise ArithmeticError(f'Exact solution at {row}')
                records.append((*row,decision))
    stream = StringIO(newline='')
    writer = csv.writer(stream,lineterminator='\n')
    writer.writerow(('x','y','exponent','z','result'))
    writer.writerows(sorted(records))
    data = stream.getvalue().encode('ascii')
    ledger_path.write_bytes(data)
    result = dict(max_root=Z, exclusive_product_cutoff=product_cut,
                  base_pairs_below_cutoff=pairs, covered_by_input_certificate=inherited_pairs,
                  exponents_screened=tested, interval_evaluations=blocks,
                  precision_bits=bits, band_divisor=bands, candidate_count=len(records),
                  candidate_ledger_sha256=sha256(data).hexdigest(),
                  exact_counts={str(n):v for n,v in sorted(exact_counts.items())}, unresolved=extras)
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(f'{pairs} unordered input pairs below xy={product_cut}, '
          f'{tested} exponent cases screened, {len(extras)} unresolved.', flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-root',type=int,default=1000)
    p.add_argument('--product-cut',type=int,default=16000)
    p.add_argument('--bits',type=int,default=128)
    p.add_argument('--band-divisor',type=int,default=1)
    p.add_argument('--prior',type=Path,required=True)
    p.add_argument('--prefix',type=Path,default=Path(__file__).with_name('prefix.csv'))
    p.add_argument('--primecount',help='Optional executable for residual prime counts through 10^15.')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--ledger',type=Path,required=True)
    args=p.parse_args()
    verify(args.max_root,args.product_cut,args.bits,args.band_divisor,args.prior,args.prefix,args.primecount,args.output,args.ledger)
