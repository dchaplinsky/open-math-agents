"""Verify the divisor gaps for the target 10^40 and the cofactor 100000."""
import argparse
import csv
import subprocess
from functools import cache
from pathlib import Path

from flint import arb, ctx

from audit import read_exact
from prime_power_roots import make_bounds
from screen import read_prefix


def check(primecount=None):
    folder = Path(__file__).resolve().parent
    prefix_file = folder / "prefix.csv"
    target = 10**40
    smaller = sorted(2**a * 5**b for a in range(41) for b in range(41)
                     if (2**a * 5**b)**2 <= target)
    coefficient_divisors = {2**a * 5**b for a in range(21) for b in range(21)}
    with (folder / "ten-billion-factor-pairs.csv").open(newline="") as table:
        reader = csv.DictReader(table)
        fields = ("smaller_factor", "larger_factor", "x", "upper_bound_on_primes_up_to_x_to_the_fourth",
                  "next_x", "lower_bound_on_primes_up_to_next_x_to_the_fourth")
        if tuple(reader.fieldnames or ()) != fields:
            raise ValueError("Unexpected factor table columns.")
        rows = [tuple(int(row[field]) for field in fields) for row in reader]
    if len(smaller) != 841 or [row[0] for row in rows] != smaller:
        raise ValueError("The table must cover all 841 smaller factors, including the square root.")
    if len(coefficient_divisors) != 441 or not coefficient_divisors.issubset(smaller):
        raise ValueError("The table must cover every divisor of 100000^4.")

    with ctx.workprec(192):
        bounds = make_bounds(read_prefix(prefix_file), confirm=True)
        for d, partner, x, upper, next_x, lower in rows:
            if not (d * partner == target and 1 <= x and next_x == x + 1
                    and bounds(x)[1] == upper < d < lower == bounds(next_x)[0]):
                raise ArithmeticError(f"Invalid gap certificate for divisor {d}.")

    with ctx.workprec(256):
        exact = read_exact(prefix_file)

        @cache
        def alternate(x):
            if x < len(exact):
                return exact[x], exact[x]
            n = x**4
            if not 2657 <= n <= 2169 * 10**22:
                raise ValueError("Endpoint outside Johnston's Proposition 3.1.")
            value = arb(n)
            log_n = value.log()
            center = log_n.ei()
            error = value.sqrt() * log_n / (8 * arb.pi()) + 2
            return (center - error).lower(), (center + error).upper()

        for d, _, x, _, next_x, _ in rows:
            if not alternate(x)[1] < d < alternate(next_x)[0]:
                raise ArithmeticError(f"The independent endpoint test failed at {d}.")

    if primecount is not None:
        endpoints = {row[i] for row in rows for i in (2, 4) if row[i] < len(exact)}
        for x in sorted(endpoints):
            output = subprocess.check_output([primecount, str(x**4), "--deleglise-rivat", "--threads=1"], text=True)
            if int(output) != exact[x]:
                raise ArithmeticError(f"Exact recount disagrees at {x}^4.")
        print(f"Recounted {len(endpoints)} exact endpoints with Deleglise–Rivat.")
    print("Verified 841 factor pairs and all 441 divisors of 100000^4.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", help="Also recompute the exact prefix endpoints with this executable.")
    check(parser.parse_args().primecount)
