"""Rebuild the exact prime-count prefix at integer fourth powers."""
import argparse
import csv
from math import isqrt
from pathlib import Path

from resolve import exact_count


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    with args.output.open('x', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(('x', 'x^4', 'pi(x^4)', 'floor(sqrt(pi(x^4)))'))
        for x in range(2, 2342):
            _, value, _ = exact_count(x)
            writer.writerow((x, x**4, value, isqrt(value)))
