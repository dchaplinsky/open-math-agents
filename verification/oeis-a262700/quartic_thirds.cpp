// Count primes modulo three by cyclically permuting primitive triples of factors.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;

Word root(Word n, unsigned k) {
    auto within = [=](Word v) {
        Wide product=1;
        for (unsigned j=0; j<k; ++j) {
            product*=v;
            if (product>n) return false;
        }
        return true;
    };
    Word r=static_cast<Word>(std::pow(static_cast<long double>(n),1.0L/k));
    while (within(r+1)) ++r;
    while (!within(r)) --r;
    return r;
}

// For n below 2^52 the division error is less than 1/(2b).
// Nonintegral n/b is at least 1/b from the next integer, and integral quotients are exact.
Wide floor_range(Word n, Word begin, Word end) {
    if (n<(Word{1}<<52)) {
        Word sum=0;
        const double value=static_cast<double>(n);
        for (Word b=begin; b<=end; ++b) sum+=static_cast<Word>(value/static_cast<double>(b));
        return sum;
    }
    Wide sum=0;
    for (Word b=begin; b<=end; ++b) sum+=n/b;
    return sum;
}

// H=(D_3(n)-floor(cuberoot(n)))/3, retaining its residue modulo three.
unsigned cyclic_triples(Word n) {
    const Word y=root(n,3);
    Wide value=(static_cast<Wide>(y)*y*y-y)/3;
    for (Word a=1; a<=y; ++a) {
        const Word u=n/a;
        Word r=static_cast<Word>(std::sqrt(static_cast<long double>(u)));
        while ((r+1)*(r+1)<=u) ++r;
        while (r*r>u) --r;
        // The two positive sums cover D_2(u) minus its part with first entry <=y.
        value+=floor_range(u,1,y)+2*floor_range(u,y+1,r)-r*r;
    }
    return value%3;
}

class PrimeResidue {
    std::vector<std::int8_t> mobius;
    std::vector<unsigned> small_pi;
    std::map<Word,unsigned> cache;
public:
    explicit PrimeResidue(Word n) {
        const Word limit=std::max<Word>(10000,root(n,3));
        std::vector<bool> prime(limit+1,true);
        mobius.assign(limit+1,1);
        small_pi.resize(limit+1);
        for (Word p=2;p<=limit;++p) {
            if (prime[p]) {
                for (Word d=p;d<=limit;d+=p) mobius[d]=-mobius[d];
                if (p<=limit/p) {
                    for (Word d=p*p;d<=limit;d+=p*p) mobius[d]=0;
                    for (Word d=p*p;d<=limit;d+=p) prime[d]=false;
                }
            }
            small_pi[p]=small_pi[p-1]+static_cast<unsigned>(prime[p]);
        }
    }
    unsigned count(Word n) {
        if (n<small_pi.size()) return small_pi[n]%3;
        if (auto it=cache.find(n);it!=cache.end()) return it->second;
        const Word y=root(n,3);
        int value=0;
        for (Word d=1;d<=y;++d) {
            if (mobius[d]) value+=mobius[d]*static_cast<int>(cyclic_triples(n/(d*d*d)));
        }
        for (unsigned k=2;(Word{1}<<k)<=n;++k) {
            if (k%3) value-=static_cast<int>((k%3)*count(root(n,k)));
        }
        const unsigned residue=(value%3+3)%3;
        cache.emplace(n,residue);
        return residue;
    }
};

int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::invalid_argument("supply one nonnegative integer below 2^63");
        const std::string input(argv[1]);
        if (input.empty() || input.find_first_not_of("0123456789")!=std::string::npos)
            throw std::invalid_argument("invalid integer");
        const Word n=std::stoull(input);
        // This bound keeps the root tests and powers of two in 64 bits.
        if (n>=(Word{1}<<63)) throw std::out_of_range("input must be less than 2^63");
        PrimeResidue solver(n);
        std::cout << solver.count(n) << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
