# Searching two million inputs for a square prime count

An exact prime count at $x=61{,}412$ gives

$$\pi(61{,}412^4)=330{,}192{,}344{,}885{,}513{,}172=574{,}623{,}655^2-45{,}853.$$

The search estimates $\pi(x^4)$ for each of the 1,977,971 integers from 22,030 through two million and uses proximity to a square to select inputs for exact prime counting. The estimates carry no individual bound on the omitted zero sum. Only an exact count or a directed exclusion elsewhere in the ledger settles an input. [Exact counts from the wider search](wide-search-exact.csv) · [Contiguous proved range](power-windows.md)

## Estimating all inputs at once

Write $t=x^4$, $L=\log t$, $s=x^2$, and $\rho=1/2+i\gamma$. For the first 2,001,052 positive ordinates use their verified bracket centers. The leading signed contribution, in units of $s/L$, is $2\operatorname{Re}\sum e^{i\gamma L}/\rho$. The first 16,384 also contribute the next two terms with coefficients $1/(L\rho^2)$ and $2/(L^2\rho^3)$. Extend the leading sum using all 99,076,598 verified bracket centers between heights 1,132,491 and 44 million. Zeros missing from these brackets and the higher zeros have unknown signs. Both affect the numerical prediction. [Construction of the brackets](grid-bound.md) · [Explicit formula and normalization](psi-targets.md)

A type-3 nonuniform fast Fourier transform evaluates the same ordinates at all the values of $L$. Splitting the high range into groups and subtracting the midpoint from each frequency and each log argument keeps the transforms small. Twelve direct trigonometric sums check the low transform. Four direct sums using every high bracket check the high transform. The independent replay changes the group boundaries. [Reproduction code](wide_quartics.py) · [FINUFFT transform definition](https://finufft.readthedocs.io/en/latest/math.html)

For the initial smooth estimate use the convergent series $R(t)=1+\sum_{k\ge1}L^k/(k\,k!\,\zeta(k+1))$. For each selected input replace the smooth approximation to the contribution of higher prime powers by the exact $C=\sum_{e\ge2}\pi(\lfloor t^{1/e}\rfloor)/e$. Evaluate $\operatorname{Ei}(L)-C-\log2-m^2$ in 192-bit interval arithmetic before converting the small difference to floating point. Subtract the signed zero contribution to predict $\pi(t)-m^2$. The ranking includes every input whose initial normalized difference has magnitude below 0.010 and at least the closest 90 per input band. All reference inputs are included independently of their distance. [Smooth center](rough_center.cpp) · [Targets by input band](wide-search-targets.csv)

The 3,403 refined cases include 575 inputs with exact prime counts. At these controls the median absolute error, measured in units of $s/L$, is 0.0002853 after rounding upward. The largest observed error is below 0.001246. The controls run from 22,030 through 136,470. At $x=61{,}412$ the prediction was about 40,131 below the candidate square, and the later exact count was 45,853 below it. The next exact evaluation gives $\pi(73{,}439^4)=814{,}989{,}110^2+131{,}795$. A further exact count gives $\pi(64{,}390^4)=630{,}319{,}274^2-119{,}619$. An independent Deleglise–Rivat computation also confirms the earlier near miss at $x=46{,}559$, where the difference is $-3{,}386$. The completed count at $x=136{,}959$ is $2{,}757{,}090{,}507^2-155{,}924$. The completed count at $x=71{,}119$ is $765{,}433{,}680^2-83{,}100$. The completed count at $x=74{,}515$ is $838{,}488{,}753^2+110{,}356$. At $x=81{,}315$ the exact count differs from the proposed square by $227{,}582$. At $x=86{,}480$ the exact count differs from the proposed square by $279{,}364$. [Control counts](wide-search-controls.csv) · [Independent count at 46,559](power-window-exact.csv)

The following commands use NumPy 2.5.5, FINUFFT 2.5.1 and python-flint 0.9.0. Supply the original low-zero table, the five directories of regenerated high brackets in increasing height order, and the shared library from primecount 9.1. The default transform group size is 3,200,000 ordinates. Repeating with 2,550,000 gives an alternative grouping. [Raw-data reproduction](grid-bound.md#reproduction)

~~~sh
c++ -O3 -std=c++20 -shared -fPIC rough_center.cpp -o rough_center.so
python3 wide_quartics.py --zero-table work/zeros6.gz \
  --bands work/band5 work/band16 work/band32 work/band44lo work/band44hi \
  --center-library ./rough_center.so --primecount-library /path/to/libprimecount.so.9.1
~~~
