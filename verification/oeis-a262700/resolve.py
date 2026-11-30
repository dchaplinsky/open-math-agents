"""Check remaining candidate inputs with two exact one-thread prime-counting algorithms."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import subprocess


def exact_count(y):
    n = y**4
    values = []
    for method in ('--gourdon', '--deleglise-rivat'):
        out = subprocess.check_output(['primecount', str(n), method, '--threads=1'], text=True)
        values.append(int(out))
    if values[0] != values[1]:
        raise ArithmeticError(f'Algorithms disagree at {y}: {values}')
    return y, values[0], values[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('screen', type=Path)
    p.add_argument('ledger', type=Path)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--max-y', type=int, required=True)
    p.add_argument('--kind', choices=('square','product','both'), default='both')
    args = p.parse_args()
    plan = json.loads(args.screen.read_text())
    needed = set()
    if args.kind in ('square','both'):
        needed.update(y for y, _ in plan['square_cases'])
    if args.kind in ('product','both'):
        needed.update(y for _, _, y, _ in plan['product_cases'])
    needed = {y for y in needed if y <= args.max_y}
    exists = args.ledger.exists()
    if exists:
        with args.ledger.open(newline='') as f:
            for row in csv.DictReader(f):
                assert row['gourdon'] == row['deleglise_rivat']
                needed.discard(int(row['y']))
    with args.ledger.open('a', newline='') as f, ThreadPoolExecutor(max_workers=args.workers) as pool:
        w = csv.writer(f)
        if not exists:
            w.writerow(('y','gourdon','deleglise_rivat'))
        for i, result in enumerate(pool.map(exact_count, sorted(needed)), 1):
            w.writerow(result)
            f.flush()
            if i % 100 == 0:
                print(f'{i}/{len(needed)} inputs checked, through y={result[0]}', flush=True)
    print(f'Finished {len(needed)} exact input checks', flush=True)


if __name__ == '__main__':
    main()
