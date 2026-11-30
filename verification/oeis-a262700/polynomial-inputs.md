# Quartic prime counts on polynomial inputs

Among the perfect powers $x\le X$, at most $O_\varepsilon(X^{10/21+\varepsilon})$ can satisfy $\pi(x^4)=m^2$. There are at least $\lfloor\sqrt X\rfloor-1$ perfect powers, so the proportion giving square counts tends to zero. A separate finite calculation excludes all 298 perfect powers $2\le x\le65{,}536$ and every integer $2\le x\le22{,}029$. [Finite evidence](#finite-exclusions) · [General equal-input bounds](pair-count.md#a-power-saving-for-equal-inputs)

## Sampling along an integer polynomial

Fix a nonconstant integer polynomial $P$ of degree $d$ with positive leading coefficient $a_d$. For $P(n)\ge2$ write $s(n)=\sqrt{\pi(P(n)^4)}$. Put $k=2d+1$ and $\eta=1/(k(k-1)+1)$. On integer blocks $Y<n\le2Y$, the fractional parts of $s(n)$ have discrepancy

$$ D_Y\ll_{P,\varepsilon}Y^{-\eta+\varepsilon}. $$

In particular, at most $O_{P,\varepsilon}(Y^{1-\eta+\varepsilon})$ positive parameters $n\le Y$ can give square prime counts. The constants may depend on the entire polynomial. The written proof uses RH through the explicit formula, the verification of RH, and Heath-Brown's derivative estimate. [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3)

**Approximation on the sparse set.** Let $L=\log Y$, $t=P(n)^4$ and $2\le T\le Y$. Use the earlier real center $f_T(y)=\sqrt{C_T(P(y))}$, where

$$
 H_T(v)=v-\sqrt v-\sum_{|\Im\rho|\le T}\frac{v^\rho}{\rho},\qquad
 C_T(z)=\frac{H_T(2)}{\log2}+\int_2^{z^4}\frac{H'_T(v)}{\log v}\,dv.
$$

Throughout a sufficiently large block $P(y)\asymp_P Y^d$. The sample points $4\log P(n)$ lie in an interval of bounded length and have separation $\gg_P1/Y$, by $P'(y)/P(y)\sim d/y$. These are the only properties of the sample locations needed in the zero-sum estimate. Explicitly, average $\psi$ on $[t,(1+\delta)t]$ with $\delta=Y^{-2d-2}$. After division by $\sqrt t$ the smoothing error is $\ll_P(\delta t+1)\log(2t)/\sqrt t\ll_P(Y^{-2}+Y^{-2d})L$. Replacing the averaged low-zero coefficients by $1/\rho$ costs $O(\delta T\log(2T))$. On $U<|\Im\rho|\le2U$ the root mean square of the remaining band is

$$
\ll_P \min(1,(\delta U)^{-1})\log(2U)(U^{-1/2}+Y^{-1/2}).
$$

This follows by the separated-sample estimate applied to the zero sum on the fixed-length log interval. Its continuous squared norm is $O(\min(1,(\delta U)^{-1})^2\log^2(2U)/U)$, and each differentiation costs a factor $U$ in the norm. Summing dyadically from $T$ gives $O_P(\log(2T)/\sqrt T+L^2/\sqrt Y)$, since $\log(1/\delta)=O_P(L)$. This bounds the root mean square of $R_T(t)/\sqrt t$ for $R_T(t)=\psi(t)-t+\sum_{|\Im\rho|\le T}t^\rho/\rho$. [Sampling and zero-band estimates](pair-count.md#density-of-equal-inputs-under-the-riemann-hypothesis) · [Integrated explicit formula](integrated-bound.md#bounding-the-primitive)

The pointwise partial-summation step is unchanged for these $t$. Subtracting the prime powers and integrating the explicit-formula tail gives

$$
\pi(t)-C_T(P(n))=\frac{R_T(t)}{\log t}
+O\left(\frac{\sqrt t\log(2T)}{T\log^2t}+t^{1/3}\log^2(2t)+1\right).
$$

Upon division by $\sqrt{\pi(t)}+\sqrt{C_T(P(n))}\gg_P\sqrt{t/L}$, the root mean square of $s-f_T$ is therefore

$$
\ll_P \frac{\log(2T)}{\sqrt{TL}}+\frac{L^{3/2}}{\sqrt Y}
       +\frac{\log(2T)}{T L^{3/2}}+Y^{-2d/3}L^{5/2}.
$$

Positivity of the center for the two choices of $T$ below follows from the zeroth-order bound in the next paragraph. The integral-tail bound follows from the pointwise primitive $\int_2^u R_T(v)\,dv\ll u^{3/2}\log(2T)/T+u$. [Partial summation and tail proof](pair-count.md#a-power-saving-for-equal-inputs)

**Derivatives.** Write $u=\log y$, $D=d/du$, and

$$ E(u)=e^{-4du}\{C_T(P(e^u))-\operatorname{li}(P(e^u)^4)\}. $$

For each fixed $j\ge0$, uniformly on the block,

$$ |D^jE|\ll_{P,j}Y^{-2d}(1+T)^{\max(1,j)}\log(2T). $$

For $j=0$ integrate the difference of the integrands, whose modulus is $\ll(1+T\log(2T))/(\sqrt v\log v)$, and include the lower endpoint. For $j\ge1$ differentiate the upper endpoint first. There are $O(T\log(2T))$ terms of modulus at most a constant times $\sqrt t$ after this differentiation. Each further differentiation costs at most $O_{P,j}(1+T)$, since all positive-order log-derivatives of $\log P(e^u)$ are bounded. The normalization contributes only constants on differentiation. [Differentiated explicit-formula center](pair-count.md#a-power-saving-for-equal-inputs)

For the main term write

$$ \sqrt{\operatorname{li}(P(y)^4)}=y^{2d}G(\log y),\qquad
c=\frac{a_d^2}{2\sqrt d}. $$

Then $G(u)=c\,u^{-1/2}+O_P(u^{-3/2})$, $G'(u)=-c\,u^{-3/2}/2+O_P(u^{-5/2})$ and $G^{(j)}(u)=O_{P,j}(u^{-1/2-j})$ for each fixed $j\ge1$. Indeed $P(e^u)e^{-du}=a_d+O_P(e^{-u})$ with differentiated errors, and $e^{-v}\operatorname{Ei}(v)$ has the expansion $\sum_{j<J}j!v^{-j-1}+O_J(v^{-J-1})$. Its differential equation $B'=1/v-B$ gives the differentiated expansions to any fixed order by taking enough terms first.

Take $T=\sqrt Y$. Through order $k=2d+1$, the normalized perturbation $E$ is $O_P(Y^{1/2-d}L)$. Taking the square root incurs only fixed powers of $L$, so $G_T(u)=\sqrt{G(u)^2+E(u)}$ has the same displayed asymptotics. Consequently

$$
 f_T^{(k)}(y)=\frac1y\prod_{j=0}^{2d}(D+j)G_T(\log y)
 =-\frac{(2d)!\,c}{2y(\log y)^{3/2}}\left(1+O_P(1/L)\right).
$$

**Discrepancy.** With $e(v)=e^{2\pi i v}$, apply Heath-Brown's $k$th-derivative bound to $-hf_T$ on a translated block. Set $A=1/(k(k-1))$ and $\lambda=h/(YL^{3/2})$. For positive integers $h$ the absolute value of the normalized sum of $e(hf_T(n))$ is

$$ \ll_{P,\varepsilon} Y^\varepsilon
  \big(\lambda^A+Y^{-A}+Y^{-2A}\lambda^{-2A/k}\big). $$

In the Erdős–Turán inequality take $H=\lfloor Y^\eta\rfloor$. The leading term at $h=H$ has exponent $-A(1-\eta)=-\eta$. The third term is $O(Y^{-2/k^2}L^{3A/k})$ uniformly for $h\ge1$, and $2/k^2>\eta$. The logarithmic weights can be absorbed in $Y^\varepsilon$. This proves the claimed discrepancy for $f_T$. For $T=\sqrt Y$ the preceding mean-square error bound gives $Y^{-1}\sum|s-f_T|^2\ll_P Y^{-1/2}L$. At most a proportion $O_P(Y^{-1/6}L)$ have error greater than $Y^{-1/6}$. Expanding or contracting any arc by that amount at both ends transfers the discrepancy to $s$, since $\eta\le1/7$. Shrinking an arc to zero bounds exact integer values, and summing dyadic blocks gives the asserted count. [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3) · [Erdős–Turán inequality, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

For $P(n)=n^2$, $k=5$ gives $O_\varepsilon(Y^{20/21+\varepsilon})$ hits among the first $Y$ square inputs. With $Y=\sqrt X$ this is $O_\varepsilon(X^{10/21+\varepsilon})$. The number of all powers with exponent at least three and value at most $X$ is $O(X^{1/3}\log X)$ by summing $\lfloor X^{1/j}\rfloor$ for $3\le j\le\log_2 X$. This proves the bound for all perfect powers.

## Several nearby polynomial inputs

Let $q=2d$. Among $Y<n\le2Y$, the number of arithmetic progressions $n,n+h,\ldots,n+qh$ all giving square counts is $O_P((\log Y)^4)$, summed over $1\le h\le c_P(\log Y)^{1/(2q)}$ for a sufficiently small constant $c_P>0$. For square inputs, this bounds progressions of five parameters whose squares all give hits. An analogous bound holds for every ordered list of $q+1$ distinct parameters of diameter at most $c_P(\log Y)^{1/(q(q+1))}$, summed over the shapes.

Use $T=Y/L^2$ on the enlarged block $[Y,3Y]$. The mean-square bound gives $\sum |s-f_T|^2\ll_P L^3$. For $j\le q$, $|D^jE|=O_P(L^{1-2q})$. Taking the square root costs $O_P(\sqrt L)$ in these derivatives. Indeed the derivatives of $G^2$ and $G^2+E$ through order $q$ are $O_P(1/L)$, and both are $\asymp_P1/L$. Differentiate $G_T-G=E/(G_T+G)$, using that the derivatives of the reciprocal denominator are $O_P(\sqrt L)$. Thus $f_T^{(q)}(y)=(\prod_{j=1}^q(D+j))G_T(\log y)\sim q!c/\sqrt{\log y}$ uniformly, with positive sign.

By $q$ integrations the forward difference $\Delta_h^q f_T(n)$ lies between positive constants times $h^q/\sqrt L$. Choose $c_P$ so that it is at most $1/2$. When all $q+1$ counts are squares, $\Delta_h^q s(n)$ is an integer. Its distance from $\Delta_h^q f_T(n)$ is therefore at least a constant times $h^q/\sqrt L$. Cauchy–Schwarz applied to the binomial coefficients bounds this squared distance by $O_q(\sum_{j=0}^q|s(n+jh)-f_T(n+jh)|^2)$. Summing over starts yields $O_P(L^4/h^{2q})$ progressions for each step. Summation over $h$ proves the claim. [Lean proof for the local integer-weight inequality](SquareError.lean)

For arbitrary offsets $0=h_0<\cdots<h_q$ put $g_j=h_j-h_{j-1}$, $V=\prod_{i<j}(h_j-h_i)$ and $a_i=V/\prod_{j\ne i}(h_i-h_j)$. The $a_i$ are signed integers. By the mean value theorem for divided differences, $\sum_i a_i f_T(n+h_i)=V f_T^{(q)}(\xi)/q!$ for some intermediate $\xi$. This lies between a positive constant times $V/\sqrt L$ and $1/2$ by the diameter assumption. Each $|a_i|\le V/\prod_jg_j$, by bounding each distance from $h_i$ below by a distinct adjacent gap. The integer-distance argument now gives $O_P(L^4/\prod_jg_j^2)$ lists of each shape. Summing over all positive gaps uses $(\sum_{g\ge1}g^{-2})^q<\infty$.

## Finite exclusions

Enumerating $b^e\le65{,}536$ with $b,e\ge2$ gives 298 distinct inputs. Independently taking the greatest common divisor of the prime exponents of every integer through $65{,}536$ gives the same set. Of these inputs 119 lie beyond the prior contiguous exclusion through $22{,}002$. Two implementations of the Büthe and Johnston bounds leave 258 candidate squares across 38 of the 119 inputs. Gourdon's exact count rules out each of the 38. The three additional candidates among the consecutive inputs $22{,}003$ through $22{,}029$ also miss. At $22{,}030$ the lower prime-count bound is $6{,}043{,}495{,}936{,}808{,}364>77{,}739{,}924^2$. Since $\pi(x^4)$ is nondecreasing, every positive root through $77{,}739{,}924$ is excluded at every input. [Finite ledger](diagonal-polynomial-inputs.csv) · [Verifier](polynomial_inputs.py) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2) · [Johnston, Proposition 3.1](https://doi.org/10.1007/s11139-022-00616-x)

Deléglise–Rivat in primecount 7.10 independently reproduces nine of the 41 Gourdon 9.1 counts. They include all three consecutive-range candidates, the two endpoints among the tested perfect powers, and the five counts closest to a square. Some inputs occur in more than one group. For example, $\pi(65{,}536^4)=425{,}656{,}284{,}035{,}217{,}743$. Among the 41 new direct counts, the closest to a square is $\pi(26{,}896^4)=114{,}705{,}571^2+1{,}809{,}266$. The published counts at powers of two give seven further individual exclusions $x=2^j$ for $17\le j\le23$, reaching $x=8{,}388{,}608$. Run the verifier with the OEIS table for an additional check of all 23 binary cases. [Prime-count table A007053](https://oeis.org/A007053/b007053.txt) · [Primecount project records](https://github.com/kimwalisch/primecount/blob/master/doc/Records.md)

~~~sh
python3 polynomial_inputs.py
python3 polynomial_inputs.py --bits 256 --powers-of-two-table /path/to/b007053.txt
~~~

## The roots near the input ten billion

Set $x_0=10^{10}$. Let $U$ bound $\pi((x_0-1)^4)$ from above and $L$ bound $\pi((x_0+1)^4)$ from below. Directed evaluation of Schoenfeld's estimate gives

$$
U=109778913446398855010651393384457748729,\qquad
L=109778913533257750658366160036093491401.
$$

For every root from $10{,}477{,}543{,}292{,}508{,}929{,}310$ through $10{,}477{,}543{,}296{,}653{,}932{,}255$, both inclusive, its square lies strictly between those bounds. The only possible input is therefore $x_0$. Of these 4,145,002,946 roots, 4,145,002,920 are excluded at every input by the certified 26-root interval at $x_0$. Whether any of the central 26 gives the actual prime count remains open. [Central interval](triangular-window.md) · [Neighbor interval and integer square-root checks](polynomial_inputs.py)
