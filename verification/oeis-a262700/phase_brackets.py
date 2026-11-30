"""Enclose the signed zero sum above the Odlyzko table using certified phase intervals."""

from array import array
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import sys

from flint import arb

from grid_zeros import CUT, SCALE, TURN, integral
from ten_billion_input import INPUT


BASE = Path(__file__).resolve().parent
HEIGHT = 44_000_000
UNIT = 2**40
TRIG = 2**20
BAND_ENDS = (5_000_000, 16_000_000, 32_000_000, 36_194_304, HEIGHT)


def trig_tables(bin_bits, radius, log_t, tau):
    bins = 2**bin_bits
    error = log_t*radius + tau*HEIGHT*SCALE/TURN + tau/(2*bins)
    lower, upper = [], []
    for i in range(bins):
        middle = (arb(i) + arb(1)/2)*tau/bins
        value = arb(middle, error).sin()*TRIG
        lower.append(integral(value.lower().floor()))
        upper.append(integral(value.upper().ceil()))
    return lower, upper


def python_sums(centers, left, right, radius, slope, bin_bits, tables):
    lower = upper = 0
    previous = None
    for m in centers:
        if not left*SCALE+radius < m < right*SCALE-radius or (
                previous is not None and m <= previous+2*radius):
            raise ValueError('Overlapping or misplaced zero bracket')
        previous = m
        index = (m*slope % TURN) >> (64-bin_bits)
        weight = (UNIT*SCALE)//m
        lower += weight*tables[0][index]
        upper += weight*tables[1][index]
    return lower, upper


def c_sums(library):
    routine = C.CDLL(str(library.resolve())).moments
    routine.argtypes = [C.POINTER(C.c_uint64), C.c_uint64, C.c_uint64, C.c_uint64,
                        C.c_uint, C.POINTER(C.c_uint64), C.c_int, C.c_uint,
                        C.POINTER(C.c_int32), C.POINTER(C.c_int64)]
    routine.restype = C.c_int

    def accumulate(centers, left, right, radius, slope, bin_bits, tables):
        count = len(centers)
        if count*(UNIT//left)*(TRIG+2) >= 2**63:
            raise OverflowError('A grid sum could overflow')
        data = (C.c_uint64*count).from_buffer(centers)
        values = []
        for table in tables:
            out = C.c_int64()
            if routine(data, count, left, right, radius, C.byref(C.c_uint64(slope)), 1,
                       bin_bits, table, C.byref(out)):
                raise ValueError('Overlapping or misplaced zero bracket')
            values.append(out.value)
        return values
    return accumulate


def high_zero_sum(directories, bin_bits, library=None, input_value=INPUT):
    """Return integer outer endpoints for the sum of t^rho/rho and its conjugates."""
    if len(directories) != len(BAND_ENDS) or not 12 <= bin_bits <= 18:
        raise ValueError('Supply five consecutive bracket bands and 12 to 18 phase bits')
    tau = 2*arb.pi()
    log_t = arb(input_value**4).log()
    slope = integral((TURN*log_t/(SCALE*tau)).floor())
    accumulate = c_sums(library) if library else python_sums
    tables = {}
    total = known = lower = upper = 0
    error = arb(0)
    previous = CUT
    for stop, directory in zip(BAND_ENDS, directories):
        manifest = BASE/'grid-zero-certificates'/f'through-{stop}.json'
        band = json.loads(manifest.read_text())
        if band['start'] != previous or band['stop'] != stop or band['scale'] != SCALE:
            raise ValueError(f'Unexpected zero band in {manifest}')
        radius = band['radius']
        rad = arb(radius)/SCALE
        if radius not in tables:
            bounds = trig_tables(bin_bits, rad, log_t, tau)
            if library:
                bounds = tuple((C.c_int32*(2**bin_bits))(*row) for row in bounds)
            tables[radius] = bounds
        for row in band['segments']:
            x, y = row['start'], row['stop']
            if x != previous or y <= x:
                raise ValueError('Gap or overlap between segments')
            count = integral(arb(y).zeta_nzeros()) - integral(arb(x).zeta_nzeros())
            k = row['brackets']
            binary = (directory/row['file']).read_bytes()
            if (count != row['total'] or not 0 <= k <= count or len(binary) != 8*k
                    or sha256(binary).hexdigest() != row['sha256']):
                raise ValueError(f'Invalid zero segment {x} to {y}')
            centers = array('Q')
            if centers.itemsize != 8:
                raise ValueError('Expected an eight-byte unsigned element')
            centers.frombytes(binary)
            if sys.byteorder != 'little':
                centers.byteswap()
            lo, hi = accumulate(centers, x, y, radius, slope, bin_bits, tables[radius])
            if lo > hi:
                raise ArithmeticError('Phase interval endpoints are inverted')
            lower += lo
            upper += hi
            left = arb(x)
            error += 2*k*(rad/left**2+1/arb(UNIT)) + k/left**2 + k/(2*left**3) + 2*(count-k)/left
            total += count
            known += k
            previous = y
        if previous != stop:
            raise ValueError('Incomplete bracket band')
    if known != 99_076_598 or total != 101_373_302:
        raise ArithmeticError('Invalid total bracket or zero count')
    q = input_value**2
    lo = q*(2*arb(lower)/(UNIT*TRIG) - error)
    hi = q*(2*arb(upper)/(UNIT*TRIG) + error)
    return [integral(lo.lower().floor()), integral(hi.upper().ceil())]
