"""Combine rigorous enclosures and exact counts, and verify the remaining public candidate table."""
import argparse
import csv
import json
from pathlib import Path
import subprocess


def rows(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))


def combine(folder, primecount=None):
    data = json.loads((folder/'screen.json').read_text())
    cases = {z:(x,y,v) for z,x,y,v in data['product_cases']}
    if len(cases) != len(data['product_cases']) or data['prefix_products']:
        raise ValueError('Unexpected original search')
    intervals = {z:[] for z in cases}
    exclusions = {}
    direct_checks = {
        'direct-intervals.csv':('large-intervals.csv','explicit-intervals.csv'),
        'integrated-direct.csv':('integrated-intervals.csv','large-intervals.csv'),
    }
    repeated = {
        'large-independent.csv': 'large-intervals.csv',
        'integrated-independent.csv': 'integrated-intervals.csv',
        'grid-confirm.csv': 'grid-intervals.csv',
    }
    for filename in ('explicit-intervals.csv','large-intervals.csv','large-independent.csv','direct-intervals.csv',
                     'integrated-intervals.csv','integrated-independent.csv','integrated-direct.csv',
                     'grid-intervals.csv','grid-confirm.csv'):
        ruled_out = set()
        seen = set()
        for r in rows(folder/filename):
            z,x,y,v,lo,hi = (int(r[k]) for k in ('z','x','y','required','lower','upper'))
            assert z not in seen and cases[z] == (x,y,v) and lo <= hi
            seen.add(z)
            intervals[z].append((lo,hi))
            miss = v < lo or v > hi
            if 'excluded' in r:
                assert int(r['excluded']) == int(miss)
            if miss:
                ruled_out.add(z)
        if filename in direct_checks:
            new, old = direct_checks[filename]
            assert seen == ruled_out == exclusions[new] - exclusions[old]
        else:
            assert seen == set(cases)
        if filename in repeated:
            assert ruled_out == exclusions[repeated[filename]]
        exclusions[filename] = ruled_out
    assert all(max(lo for lo,_ in r) <= min(hi for _,hi in r) for r in intervals.values())

    previous = json.loads((folder/'first-product-exact.json').read_text())
    assert previous['gourdon'] == previous['deleglise_rivat']
    exact = {previous['z']:previous['gourdon']}
    assert cases[previous['z']] == (previous['x'],previous['y'],previous['target'])
    for r in rows(folder/'additional-exact.csv'):
        z,x,y,v,n = (int(r[k]) for k in ('z','x','y','required_prime_count','y_fourth'))
        assert z not in exact and cases[z] == (x,y,v) and n == y**4
        results = {column:int(r[column]) for column in
                   ('gourdon_7_10','gourdon_9_1','deleglise_rivat_9_1') if r[column]}
        assert results and len(set(results.values())) == 1
        value = next(iter(results.values()))
        methods = {'--deleglise-rivat' if key.startswith('deleglise') else '--gourdon' for key in results}
        if primecount:
            for method in methods:
                out = subprocess.check_output([primecount,str(n),method],text=True)
                assert int(out) == value
        exact[z] = value
    for z, value in exact.items():
        assert all(lo <= value <= hi for lo,hi in intervals[z])
        if cases[z][2] == value:
            raise ArithmeticError(f'Exact fourth-power product found at z={z}')
    resolved = set(exact).union(*exclusions.values())
    return [(z,*cases[z]) for z in sorted(set(cases)-resolved)]


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder', type=Path, default=Path(__file__).parent)
    p.add_argument('--primecount', help='Optionally rerun the expensive exact counts with this executable.')
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    remaining = combine(args.folder,args.primecount)
    actual = [tuple(int(r[k]) for k in ('z','x','y','required_prime_count'))
              for r in rows(args.folder/'remaining-products.csv')]
    assert actual == remaining
    print(f'{len(remaining)} triples remain; the first is {remaining[0][:3]}.')
