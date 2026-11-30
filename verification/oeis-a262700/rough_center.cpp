#include <cmath>
#include <cstddef>
#include <cstdint>
#include <vector>

// The smooth Riemann R-function is used only to order proposed prime counts.
extern "C" void residuals(std::uint32_t first, std::size_t count,
                          const double* zero_sum, std::uint64_t* roots, double* offsets) {
    constexpr unsigned terms = 190;
    std::vector<long double> weight(terms + 1);
    for (unsigned k = 1; k <= terms; ++k)
        weight[k] = 1.0L/(k*(k < 70 ? std::riemann_zeta(static_cast<long double>(k+1)) : 1.0L));
    for (std::size_t i = 0; i < count; ++i) {
        const long double x = first + i, logarithm = 4*std::log(x), scale = x*x/logarithm;
        long double term = 1, total = 1, compensation = 0;
        for (unsigned k = 1; k <= terms; ++k) {
            term *= logarithm/k;
            const long double increment = term*weight[k] - compensation;
            const long double next = total + increment;
            compensation = (next-total)-increment;
            total = next;
            if (k > logarithm && term*weight[k] < 0.001L) break;
        }
        const long double corrected = total - scale*zero_sum[i];
        const auto m = static_cast<std::uint64_t>(std::sqrt(corrected)+0.5L);
        roots[i] = m;
        offsets[i] = static_cast<double>((total-static_cast<long double>(m)*m)/scale-zero_sum[i]);
    }
}
