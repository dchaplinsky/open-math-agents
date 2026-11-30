// Cross-check rational floor blocks at integer boundaries, and all three parity prefixes.
#define main quartic_parity_command
#include "quartic_parity.cpp"
#undef main
#include <random>

unsigned direct_block(u128 n, u64 b, u64 h) {
    unsigned parity = 0;
    for (u64 t = 0; t < h; ++t) parity ^= static_cast<unsigned>((n/(b-t)) & 1);
    return parity;
}

void check_blocks() {
    std::mt19937_64 random(939127);
    for (unsigned i = 0; i < 12'000; ++i) {
        const unsigned bits = 34+random()%56;
        const u128 lower = u128{1} << (bits-1);
        const u128 offset = static_cast<u128>(random()) << (bits > 64 ? bits-64 : 0);
        u128 n = lower+offset%lower;
        const u64 r = square_root(n);
        const u64 scale = integer_root(n,3)+1;
        u64 b = std::max(scale+1, r/(1+random()%19));
        if (i%3 == 0) b = r;
        // Put the first ordinate on an integer or immediately to either side.
        if (i%5 < 3) n = (n/b)*b+(i%5 == 1)-(i%5 == 2);
        u64 h = std::max(u64{1}, (b+1)/(integer_root(n,3)+2));
        if (i%4 == 0) h = 1+random()%h;
        if (floor_block(n,b,h) != direct_block(n,b,h))
            throw std::logic_error("rational block differs from direct floor sum");
    }
}

void check_prefixes() {
    constexpr u64 limit = 1'500'000;
    const Parity solver(limit);
    std::vector<bool> prime(limit+1,true), squarefree(limit+1,true), prime_power(limit+1,false);
    prime[0] = prime[1] = squarefree[0] = false;
    for (u64 p = 2; p <= limit; ++p) {
        if (!prime[p]) continue;
        for (u64 j = p*p; j <= limit; j += p) prime[j] = false;
        for (u64 j = p*p; j <= limit; j += p*p) squarefree[j] = false;
        for (u64 j = p; j <= limit; j *= p) prime_power[j] = true;
    }
    unsigned primes = 0, powers = 0, free = 0;
    for (u64 j = 0; j <= limit; ++j) {
        primes ^= prime[j];
        powers ^= prime_power[j];
        free ^= squarefree[j];
        if (j >= 2200 && j%1271 != 0 && j != limit) continue;
        if (solver.prime_count(j) != primes || solver.prime_power_count(j) != powers
                || solver.squarefree_sum(j) != free)
            throw std::logic_error("prefix differs from independent sieve at "+std::to_string(j));
        if (j < 16 || j%(13*1271) == 0 || j == limit) {
            for (unsigned parts : {3u,7u,19u}) {
                unsigned split = 0;
                for (unsigned part = 0; part < parts; ++part)
                    split ^= solver.prime_count(j,part,parts);
                if (split != primes) throw std::logic_error("split prime-count parity differs");
            }
        }
    }
}

int main() {
    check_blocks();
    check_prefixes();
    std::cout << "12,000 floor blocks and sampled prefixes through 1,500,000 agree.\n";
}
