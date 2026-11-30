"""Find a simultaneous local square among small fourth-power inputs for every tested prime pair."""
import argparse
from math import isqrt
from pathlib import Path

from flint import fmpz
from screen import read_prefix


def prime_list(bound):
    flags = bytearray(b'\x01')*(bound+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound)+1):
        if flags[p]:
            flags[p*p::p] = bytes((bound-p*p)//p+1)
    return [p for p, flag in enumerate(flags) if flag]


def local_square(value, p, euler=False):
    n = value
    odd = False
    while n % p == 0:
        n //= p
        odd = not odd
    if odd:
        return False
    if p == 2:
        return n % 8 == 1
    if euler:
        return pow(n, (p-1)//2, p) == 1
    return fmpz(n).jacobi(p) == 1


def check(pair_bound, max_input, prefix, euler=False):
    primes = prime_list(pair_bound)
    prime_patterns = [0]*len(primes)
    columns = []
    for x, value in enumerate(prefix[:max_input-1], 2):
        packed = bytearray((len(primes)+7)//8)
        bit = 1 << (x-2)
        for j,p in enumerate(primes):
            if local_square(value, p, euler):
                packed[j//8] |= 1 << (j%8)
                prime_patterns[j] |= bit
        columns.append(int.from_bytes(packed, 'little'))
    all_primes = (1 << len(primes))-1
    worst, pair = 0, None
    for j, accepted in enumerate(prime_patterns):
        remaining = all_primes
        while accepted:
            bit = accepted & -accepted
            i = bit.bit_length()-1
            new_remaining = remaining & ~columns[i]
            if not new_remaining:
                if i+2 > worst:
                    k = (remaining & -remaining).bit_length()-1
                    worst, pair = i+2, (primes[j], primes[k])
                break
            remaining, accepted = new_remaining, accepted-bit
        else:
            k = (remaining & -remaining).bit_length()-1
            raise ValueError(f'No joint witness found for {primes[j]}, {primes[k]}')
    p,q = pair
    first = next(x for x,n in enumerate(prefix,2) if local_square(n,p,euler) and local_square(n,q,euler))
    if first != worst:
        raise ValueError('The extremal pair failed its direct check')
    return len(primes),worst,pair


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prefix', type=Path, default=Path(__file__).with_name('prefix.csv'))
    parser.add_argument('--bound',type=int,default=10**6)
    parser.add_argument('--max-input',type=int,default=123)
    parser.add_argument('--euler',action='store_true')
    args=parser.parse_args()
    if args.bound < 2 or not 2 <= args.max_input <= 2341:
        parser.error('Use a prime bound of at least two and an input limit between two and 2341.')
    count,worst,pair=check(args.bound,args.max_input,read_prefix(args.prefix),args.euler)
    print(f'{count} primes, {count*(count+1)//2} unordered pairs including repeats. Largest first simultaneous input {worst}, attained at {pair}.')
