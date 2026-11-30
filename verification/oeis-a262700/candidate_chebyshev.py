"""Necessary Chebyshev-function deviations for two proposed square counts."""
from flint import arb, ctx

from prime_power_windows import verify_primitive
from ten_billion_input import reciprocal_square_bound

CASES = ((629734, 234067**2), (2503191, 907397**2))


def necessary_interval(x, m, independent):
    n = x**4
    q = arb(x*x)
    t = arb(n)
    log_t = 4*arb(x).log() if independent else t.log()
    log_q = log_t/2
    li_q = log_q.ei() if independent else q.li()
    li_t = log_t.ei() if independent else t.li()
    assert 2657 <= x*x <= 10**19
    # Büthe (1.9) and (1.10), with the two-unit allowance for the li convention.
    prime_error = (arb(39)/20 + (arb(39)/10+arb(39)/(2*log_q))/log_q)*x/log_q
    lower_correction = (li_q-prime_error-2)/2
    upper_correction = (li_q+2)/2
    for j in range(3, n.bit_length()):
        root = (log_t/j).exp() if independent else t.root(j)
        upper_correction += root/j

    anchor = arb(10**6)
    height = arb(3*10**12)
    k = reciprocal_square_bound(height, arb(28)/100)/2
    coefficient = arb(1)/20+(2+k)/anchor.sqrt()+1/(anchor*anchor.sqrt())
    left_term = (coefficient*anchor.sqrt()+k*anchor)/anchor.log()**2
    assert left_term < 1 and (1+2/anchor.log())/(1-2/anchor.log()) < arb(15)/11
    d_error = 145 + ((arb(13)/3)*coefficient*q+(arb(26)/11)*k*t)/log_t**2
    difference = (m*m-li_t)*log_t/q
    lo = difference+(lower_correction-d_error)*log_t/q
    hi = difference+(upper_correction+d_error)*log_t/q
    return difference, lo, hi


def verify(bits):
    ctx.prec = bits
    verify_primitive()
    for x, m in CASES:
        d, lo, hi = necessary_interval(x, m, bits >= 192)
        if x == 629734:
            assert d > arb(23)/100 and lo > arb(12492)/10000 and hi < arb(13121)/10000
        else:
            assert d < -arb(176)/10 and lo > -arb(17026)/1000 and hi < -arb(162734)/10000
        print(f'x={x}, normalized target minus li: {d.str(8)}, necessary (psi(t)-t)/sqrt(t) in ({lo.str(8)}, {hi.str(8)})')


if __name__ == '__main__':
    for precision in (128, 256):
        verify(precision)
