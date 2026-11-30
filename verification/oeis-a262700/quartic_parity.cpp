// Prime-count parity from strict coprime factor pairs and squarefree prefixes.
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

unsigned bit_length(u128 n) {
    const u64 high = static_cast<u64>(n >> 64);
    return high ? 64+std::bit_width(high) : std::bit_width(static_cast<u64>(n));
}

template<typename Word>
u64 square_root(Word n) {
    u64 r = static_cast<u64>(std::sqrt(static_cast<long double>(n)));
    while (static_cast<u128>(r+1)*(r+1) <= n) ++r;
    while (static_cast<u128>(r)*r > n) --r;
    return r;
}

bool power_at_most(u64 v, unsigned e, u128 n) {
    u128 result = 1;
    for (unsigned j = 0; j < e; ++j) {
        result *= v;
        if (result > n) return false;
    }
    return true;
}

u64 integer_root(u128 n, unsigned e) {
    if (e == 2) return square_root(n);
    u64 r = static_cast<u64>(std::pow(static_cast<long double>(n), 1.0L/e));
    while (power_at_most(r+1, e, n)) ++r;
    while (!power_at_most(r, e, n)) --r;
    return r;
}

// Last continued-fraction convergent with denominator at most limit.
template<typename Word>
std::pair<u64,u64> slope(Word numerator, Word denominator, u64 limit) {
    u64 p0 = 0, p1 = 1, q0 = 1, q1 = 0;
    while (denominator) {
        const Word a = numerator/denominator;
        if (q1 && a > (limit-q0)/q1) break;
        const u64 p = static_cast<u64>(a)*p1+p0, q = static_cast<u64>(a)*q1+q0;
        p0 = p1; p1 = p; q0 = q1; q1 = q;
        const Word next = numerator%denominator;
        numerator = denominator;
        denominator = next;
    }
    return {p1,q1};
}

// Sum floor((a*t+c)/q) for 0 <= t < h via the Euclidean algorithm.
u64 linear_floor_sum(u64 h, u64 q, u64 a, u64 c) {
    u64 sum = 0;
    for (;;) {
        sum += h*(h-1)/2*(a/q) + h*(c/q);
        a %= q;
        c %= q;
        const u64 top = a*h+c;
        if (top < q) return sum;
        h = top/q;
        c = top%q;
        std::swap(a,q);
    }
}

u64 inverse(u64 a, u64 q) {
    std::int64_t x = 0, y = 1;
    u64 u = q, v = a%q;
    while (v) {
        const auto next = x-static_cast<std::int64_t>(u/v)*y;
        x = y; y = next;
        const u64 w = u%v;
        u = v; v = w;
    }
    if (u != 1) throw std::logic_error("nonprimitive slope");
    return static_cast<u64>(x < 0 ? x+static_cast<std::int64_t>(q) : x);
}

// On this progression t=t0+q*i and the integral ordinate y=y0+p*i.
// The product (b-t)*y is concave, so its values above n form one interval.
u64 under_hyperbola(u128 n, u64 b, u64 p, u64 q, u64 t0, u64 y0, u64 length) {
    auto product = [&](u64 i) -> u128 {
        return static_cast<u128>(b-(t0+q*i))*(y0+p*i);
    };
    if (length <= 6) {
        u64 count = 0;
        for (u64 i = 0; i < length; ++i) count += product(i) <= n;
        return count;
    }
    if (product(0) > n && product(length-1) > n) return 0;
    u64 left = 0, right = length-1;
    while (left < right) {
        const u64 mid = (left+right)/2;
        if (product(mid) <= product(mid+1)) left = mid+1;
        else right = mid;
    }
    const u64 peak = left;
    if (product(peak) <= n) return length;
    left = 0;
    right = peak;
    while (left < right) {
        const u64 mid = (left+right)/2;
        if (product(mid) <= n) left = mid+1;
        else right = mid;
    }
    const u64 first_above = left;
    left = peak;
    right = length;
    while (left < right) {
        const u64 mid = (left+right)/2;
        if (product(mid) > n) left = mid+1;
        else right = mid;
    }
    return length-(left-first_above);
}

template<typename Word>
unsigned floor_block(Word n, u64 b, u64 h) {
    const auto [p,q] = slope(n,static_cast<Word>(b)*b,h);
    const u64 c = static_cast<u64>((static_cast<u128>(q)*n)/b);
    u64 sum = linear_floor_sum(h,q,p,c);
    const u64 inv = inverse(p,q);
    // The graph is within (-1/q,3/q) of the line (c+p*t)/q.
    // Only the three levels q*y-(c+p*t) = 0,1,2 can change the floor.
    for (u64 offset = 0; offset < 3; ++offset) {
        const u64 t0 = (q-(c+offset)%q)*inv%q;
        const u64 y0 = (c+p*t0+offset)/q;
        const u64 length = (h-1-t0)/q+1;
        sum ^= under_hyperbola(n,b,p,q,t0,y0,length);
        if (offset == 0) sum ^= length;
    }
    return sum & 1;
}

// Count all strict factor pairs a < b with a*b <= n, retaining only the low bit.
template<typename Word>
unsigned strict_pairs_word(Word n) {
    const u64 r = square_root(n);
    const u64 scale = integer_root(n,3)+1;
    u64 sum = ((r%4 == 1) || (r%4 == 2));
    u64 b = r;
    for (;;) {
        const u64 h = (b+1)/(scale+1);
        if (h <= 48) break;
        sum ^= floor_block(n,b,h);
        b -= h;
    }
    for (u64 a = 1; a <= b; ++a) sum ^= static_cast<u64>(n/a);
    return sum & 1;
}

unsigned strict_pairs(u128 n) {
    if (n <= std::numeric_limits<u64>::max()) return strict_pairs_word(static_cast<u64>(n));
    return strict_pairs_word(n);
}

u64 cutoff(u128 n) {
    return u64{1} << (2*bit_length(n)/7);
}

struct Parity {
    u64 base;
    std::vector<std::uint8_t> squarefree, prefix;
    std::vector<std::uint32_t> primes;

    explicit Parity(u128 n) {
        const unsigned bits = bit_length(n);
        base = std::max(u64{1024}, u64{2} << ((3*bits+13)/14));
        std::vector<bool> flags(base+1, true);
        for (u64 p = 2; p*p <= base; ++p)
            if (flags[p])
                for (u64 t = p*p; t <= base; t += p) flags[t] = false;
        for (u64 p = 2; p <= base; ++p)
            if (flags[p]) primes.push_back(static_cast<std::uint32_t>(p));
        squarefree = squarefree_segment(0,base);
        prefix.resize(base+1);
        for (u64 i = 1; i <= base; ++i) prefix[i] = prefix[i-1]^squarefree[i];
    }

    std::vector<std::uint8_t> squarefree_segment(u64 lo, u64 hi) const {
        std::vector<std::uint8_t> segment(hi-lo+1,1);
        for (u64 p : primes) {
            const u64 pp = p*p;
            if (pp > hi) break;
            for (u64 t = ((lo+pp-1)/pp)*pp; t <= hi; t += pp) segment[t-lo] = 0;
        }
        if (lo == 0) segment[0] = 0;
        return segment;
    }

    // Prefix of the squarefree indicator modulo two. Mobius(d) mod 2 is
    // this same indicator, so the grouped inner sums admit another root step.
    unsigned squarefree_sum(u64 n) const {
        if (n <= base) return prefix[n];
        const u64 u = integer_root(n,3);
        if (u > base) throw std::logic_error("squarefree base too short");
        unsigned value = 0;
        for (u64 d = 1; d <= u; ++d)
            if (squarefree[d]) value ^= (n/(d*d)) & 1;
        for (u64 j = 1; j <= n/((u+1)*(u+1)); ++j)
            value ^= squarefree_sum(square_root(n/j)) ^ prefix[u];
        return value;
    }

    // Requests decrease because t = floor(sqrt(n/j)) and j increases.
    struct DescendingPrefix {
        const Parity& owner;
        u64 last, low = 0;
        unsigned value;
        std::vector<std::uint8_t> segment;

        DescendingPrefix(const Parity& p, u64 start)
            : owner(p), last(start), value(p.squarefree_sum(start)) {}

        unsigned at(u64 t) {
            if (t <= owner.base) return owner.prefix[t];
            if (t > last) throw std::logic_error("out-of-order squarefree prefix");
            while (last > t) {
                if (segment.empty() || last < low) {
                    low = (last > owner.base ? last-owner.base+1 : 1);
                    segment = owner.squarefree_segment(low,last);
                }
                const u64 first = std::max(t+1,low);
                for (u64 v = first; v <= last; ++v) value ^= segment[v-low];
                last = first-1;
            }
            return value;
        }
    };

    // The parity of the number of strict factor pairs at j is the second
    // lowest bit of tau(j), including at squares. Factor a segment at a time.
    std::vector<std::uint8_t> divisor_segment(u64 lo, u64 hi) const {
        std::vector<u64> remaining(hi-lo+1);
        std::vector<std::uint8_t> divisors(hi-lo+1,1);
        for (u64 j = lo; j <= hi; ++j) remaining[j-lo] = j;
        for (u64 p : primes) {
            if (p*p > hi) break;
            for (u64 j = ((lo+p-1)/p)*p; j <= hi; j += p) {
                u64& v = remaining[j-lo];
                unsigned exponent = 0;
                do { v /= p; ++exponent; } while (v % p == 0);
                divisors[j-lo] = (divisors[j-lo]*(exponent+1)) & 3;
            }
        }
        for (u64 j = lo; j <= hi; ++j)
            if (remaining[j-lo] > 1) divisors[j-lo] = (2*divisors[j-lo]) & 3;
        return divisors;
    }

    unsigned prime_power_count(u128 n, unsigned part = 0, unsigned parts = 1) const {
        const u64 y = cutoff(n);
        const u64 k = static_cast<u64>(n/((y+1)*(y+1)));
        const u64 z = u64{1} << (12*bit_length(n)/35);
        if (square_root(std::max(k,z)) > base) throw std::logic_error("insufficient sieve primes");
        // Cubic boundaries balance the divisor-sum work, proportional to d^(-2/3).
        const auto head_boundary = [=](u128 i) {
            return static_cast<u64>(y*i*i*i/(static_cast<u128>(parts)*parts*parts));
        };
        const u64 head_end = head_boundary(static_cast<u128>(part)+1);
        unsigned value = 0;
        for (u64 lo = head_boundary(part)+1; lo <= head_end; lo += base) {
            const u64 hi = std::min(head_end,lo+base-1);
            const auto flags = squarefree_segment(lo,hi);
            for (u64 d = lo; d <= hi; ++d)
                if (flags[d-lo]) value ^= strict_pairs(n/(d*d));
        }
        const u64 first = static_cast<u64>(static_cast<u128>(k)*part/parts)+1;
        const u64 last = static_cast<u64>(k*(static_cast<u128>(part)+1)/parts);
        if (first > last) return value;
        const unsigned at_y = squarefree_sum(y);
        DescendingPrefix decreasing(*this,std::min(z,square_root(n/first)));
        for (u64 lo = first; lo <= last; lo += base) {
            const u64 hi = std::min(last,lo+base-1);
            const auto tau = divisor_segment(lo,hi);
            for (u64 j = lo; j <= hi; ++j) {
                if (tau[j-lo] & 2) {
                    const u64 t = square_root(n/j);
                    value ^= (t > z ? squarefree_sum(t) : decreasing.at(t)) ^ at_y;
                }
            }
        }
        return value;
    }

    unsigned prime_count(u128 n, unsigned part = 0, unsigned parts = 1) const {
        if (n <= base)
            return part == 0 &&
                ((std::upper_bound(primes.begin(), primes.end(), static_cast<u64>(n))-primes.begin()) & 1);
        unsigned value = prime_power_count(n,part,parts);
        // The small prime-power correction belongs to just one part.
        if (part != 0) return value;
        const unsigned bits = bit_length(n);
        for (unsigned e = 2; e < bits; ++e)
            value ^= prime_count(integer_root(n,e));
        return value;
    }
};

unsigned part_argument(const std::string& input) {
    if (input.empty() || input.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("parts must be nonnegative decimal integers");
    const unsigned long value = std::stoul(input);
    if (value > std::numeric_limits<unsigned>::max())
        throw std::out_of_range("part exceeds the unsigned integer range");
    return static_cast<unsigned>(value);
}

int main(int argc, char** argv) {
    try {
        if (argc != 2 && argc != 4)
            throw std::invalid_argument("supply N, optionally followed by part and number of parts");
        const unsigned part = argc == 4 ? part_argument(argv[2]) : 0;
        const unsigned parts = argc == 4 ? part_argument(argv[3]) : 1;
        if (part >= parts) throw std::invalid_argument("require 0 <= part < number of parts");
        const std::string input(argv[1]);
        if (input.empty() || input.find_first_not_of("0123456789") != std::string::npos)
            throw std::invalid_argument("N must be a nonnegative decimal integer");
        u128 n = 0;
        for (char digit : input) {
            n = n*10+static_cast<unsigned>(digit-'0');
            if (n >= (u128{1} << 90))
                throw std::out_of_range("this fixed-width implementation accepts N < 2^90");
        }
        const Parity solver(n);
        std::cout << solver.prime_count(n,part,parts) << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
