/* Integer sign checks for Hardy Z on a dyadic grid. The tables and error bounds
   are supplied by interval arithmetic in grid_zeros.py. */
#include <stdint.h>

#define SCALE 16384
#define BINS 16384
#define MAX_GRID 512

static int64_t z_score(uint64_t offset, uint64_t start, uint64_t ph0,
                       uint64_t ph1, uint64_t ph2, int64_t correction,
                       unsigned int n, const uint64_t *logcoef,
                       const int32_t *weight, const int32_t *cosine)
{
    uint64_t phase = ph0 + offset * (ph1 + offset * ph2);
    uint64_t t = start + offset;
    int64_t total = correction;
    for (unsigned int j = 0; j < n; ++j) {
        uint64_t q = phase - t * logcoef[j];
        unsigned int k = (unsigned int)(q >> 50);
        int64_t u = (q >> 42) & 255;
        int64_t c = (int64_t)cosine[k] * 256 + u * (cosine[k+1] - cosine[k]);
        total += c * weight[j];
    }
    return total;
}

static double cubic(double a, double b, double c, double d, double t)
{
    return b + t * (c-a + t * (2*a-5*b+4*c-d + t * (3*b-3*c+d-a))) * 0.5;
}

/* Only the final pair of integer sign tests is used as evidence. Cubic
   interpolation and the optional secant correction propose where to test. */
int locate(uint64_t start, int width, int samples, int radius, int n,
           uint64_t ph0, uint64_t ph1, uint64_t ph2, int64_t correction, int64_t error,
           const uint64_t *logcoef, const int32_t *weight, const int32_t *cosine,
           uint64_t *out)
{
    if (width < 1 || width > 32 || samples < 1 || samples > 16) return -1;
    int points = width * samples, step = SCALE / samples, used = 0;
    if (points < 2 || points > MAX_GRID || SCALE % samples ||
        radius < 1 || radius >= step || error <= 0) return -1;
    double v[MAX_GRID+1];
    for (int j=0; j<=points; ++j)
        v[j] = (double)z_score(j*step,start,ph0,ph1,ph2,correction,n,logcoef,weight,cosine);
    for (int j=0; j<points; ++j) {
        if ((v[j]<0) == (v[j+1]<0)) continue;
        double f0 = j ? v[j-1] : 2*v[j]-v[j+1];
        double f3 = j+2 <= points ? v[j+2] : 2*v[j+1]-v[j];
        double lo=0, hi=1;
        for (int k=0; k<12; ++k) {
            double m = (lo+hi)/2;
            if ((cubic(f0,v[j],v[j+1],f3,m)<0) == (v[j]<0)) lo=m;
            else hi=m;
        }
        int center = j*step + (int)(step*(lo+hi)/2+0.5);
        for (int attempt=0; attempt<2; ++attempt) {
            if (center-radius <= 0 || center+radius >= width*SCALE) break;
            if (used && start+center <= out[used-1]+2*(uint64_t)radius) break;
            int64_t l = z_score(center-radius,start,ph0,ph1,ph2,correction,n,logcoef,weight,cosine);
            int64_t r = z_score(center+radius,start,ph0,ph1,ph2,correction,n,logcoef,weight,cosine);
            if ((l < -error && r > error) || (r < -error && l > error)) {
                out[used++] = start+center;
                break;
            }
            if (r == l) break;
            double next = center-radius-(2.0*radius*l)/((double)r-(double)l);
            if (!(next >= j*step && next <= (j+1)*step)) break;
            center = (int)(next+0.5);
        }
    }
    return used;
}

/* Accumulate one fixed-point sine sum per argument. Python checks a uniform
   bound for the absolute sum before calling. */
int moments(const uint64_t *q, uint64_t count, uint64_t start, uint64_t stop,
            unsigned radius, const uint64_t *slope, int targets, unsigned bin_bits,
            const int32_t *sine, int64_t *totals)
{
    for (int j=0; j<targets; ++j) totals[j]=0;
    for (uint64_t i=0; i<count; ++i) {
        uint64_t m=q[i];
        if (m<=start*SCALE+radius || m>=stop*SCALE-radius ||
            (i && m<=q[i-1]+2*radius)) return -1;
        int64_t weight=(int64_t)(((uint64_t)1 << 54)/m); /* 2^40 * SCALE */
        for (int j=0; j<targets; ++j) {
            unsigned ix=(unsigned)((m*slope[j]) >> (64-bin_bits));
            totals[j]+=weight*(int64_t)sine[ix];
        }
    }
    return 0;
}

/* Expose the same integer enclosure center for independent FLINT value checks. */
int64_t grid_score(uint64_t offset, uint64_t start, uint64_t ph0,
                   uint64_t ph1, uint64_t ph2, int64_t correction, unsigned n,
                   const uint64_t *logs, const int32_t *weight, const int32_t *cosine)
{
    return z_score(offset,start,ph0,ph1,ph2,correction,n,logs,weight,cosine);
}
