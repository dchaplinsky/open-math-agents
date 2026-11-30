# Can the prime count at ten billion to the fourth be a square?

Write $t=10^{40}$, $P=\pi(t)$, $q=\sqrt t$, $L=\log t$ and $s=q/L$. The 224-bit enclosure gives

$$
109{,}778{,}913{,}489{,}828{,}302{,}545{,}769{,}034{,}916{,}747{,}181{,}288
\ \le P\le\
109{,}778{,}913{,}489{,}828{,}303{,}108{,}504{,}849{,}563{,}158{,}714{,}797 .
$$

This interval contains **26 squares**. Their roots are the consecutive integers from $10{,}477{,}543{,}294{,}581{,}430{,}770$ through $10{,}477{,}543{,}294{,}581{,}430{,}795$. The lower endpoint clears the previously possible square with root ending in 769 by 108,547,005,607,249,927. A separate 192-bit run clears it by 48,790,729,556,350,430. The 26 squares occupy just $0^2,1^2,\ldots,14^2$ modulo 256. Knowing the actual residue would exclude a square in 241 of the 256 cases. The count and its residue remain unknown. [Certificate](triangular-window.json) · [Previous 27-square enclosure](zero-screen.md#a-logarithmic-average-at-ten-billion) · [Modular formulas](prime-count-bits.md)

There is a limit to what adjusting the average can achieve. For the class of bounds specified below, every choice of averaging weights, even with exact information on the zeros of height through 44 million, leaves the 24 squares with roots ending in 771 through 794 inside the resulting count interval. We also prove a square must survive with the cutoff increased to $3.5\cdot10^{18}$. Both statements concern the widths of these bounds. [Proof of the limit](#a-limit-on-absolute-values-in-the-zero-sum)

Each of the 26 roots requires a separate interval for $(\psi(10^{40})-10^{40})/10^{20}$, of width at most 0.00000110. If this deviation lies strictly between −8.19876261 and 11.10158429, every square is excluded. [Exact conversion and intervals](psi-targets.md)

## A triangular average

Use the usual Chebyshev functions $\psi(v)=\sum_{p^j\le v}\log p$ and $\theta(v)=\sum_{p\le v}\log p$. Write $V=44{,}000{,}000$, $c=27/2$, $H=q/c$, $D=3/H$ and $K(u)=2(1-u/D)/D$ on $[0,D]$. This density has mean $1/H$. Monotonicity puts $\psi(t)$ between the averages of $\psi(te^{-u})$ and $\psi(te^u)$ against $K(u)$. The averaged explicit formula has main term $t\int K(u)e^{\pm u}\,du$, nontrivial-zero terms $-t^\rho\int K(u)e^{\pm \rho u}\,du/\rho$, and the average of $g(u)=-\log(2\pi)-\tfrac12\log(1-t^{-2}e^{-2u})$ at $\pm u$. This follows by integration by parts in the integrated explicit formula. Bounded variation of the weight gives absolute convergence after averaging. We use $\rho=1/2+i\gamma$ for every nontrivial zero. [Dudek, explicit formula and its integration](https://arxiv.org/pdf/1402.6417#page=3) · [Lean FRO and Mathlib Initiative, verification of RH](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

The following errors are in units of $q$. The shift of the main term is at most $c e^D$, by the mean-value theorem and the mean of $K$. The constant and trivial-zero terms cost less than $3/q$. Replacing the average multiplier of a zero with $|\gamma|\le V$ by 1 costs at most $e^{D/2}/H$ per signed zero, since $|e^{\pm\rho u}-1|\le|\rho|u e^{D/2}$.

For the remaining zeros let $\phi(z)=\int_0^3(2/3)(1-u/3)e^{izu}\,du$. Direct integration gives

$$
F(z)=|\phi(z)|=\frac{2\sqrt{(1-\cos(3z))^2+(3z-\sin(3z))^2}}{9z^2}.
$$

The normalized cost per signed zero is bounded by $F(|\gamma|/H)/|\gamma|+e^{D/2}/\gamma^2$. Indeed, removing the factor $e^{\pm u/2}$ in the average changes its multiplier by at most $e^{D/2}/|\gamma|$. Integration by parts gives this estimate since $K(u)(e^{\pm u/2}-1)$ vanishes at both ends. The integral of the absolute derivative is at most $e^{D/2}$, half from differentiating each factor. Also $F\le1$ and $|F'|\le\min(1,1/z)$ almost everywhere. The first derivative bound uses the mean of the scaled density. For the second, integrate by parts in $\phi'$. The function $u(2/3)(1-u/3)$ vanishes at both ends and has total variation 1.

Let $N(v)$ count zeros with $0<\gamma\le v$, with multiplicity. For $v\ge2\pi$, write $N(v)=v\log(v/(2\pi e))/(2\pi)+7/8+E(v)$ with $|E(v)|\le d\log v$, $d=0.28$. The derivative of $F(v/H)/v$ has absolute value at most $2/v^2$. Partial summation over $v>V$ and conjugate pairing bound the first part of the tail by

$$
\frac1\pi\int_{V/H}^\infty F(z)\log(Hz/(2\pi))\,\frac{dz}{z}
+\frac{2d(3\log V+2)}{V}.
$$

For the second part use
$\sum_{|\gamma|>V}\gamma^{-2}\le (\log(V/(2\pi))+1)/(\pi V)+2d(2\log V+1/2)/V^2$, by the same partial summation. [Lee and Nosal, equation (8)](https://arxiv.org/pdf/2312.05628#page=3)

For the integral start with $F\le1$ through $z=1$. Correct that baseline on cells of width $1/n$ from $1/32$ to 128. In each cell $[a,b]$, an upper bound is $\min(1,F((a+b)/2)+\min(1,1/a)/(2n))$. The integrated weight is exactly $\log(b/a)(\log(H/(2\pi))+\log(ab)/2)$. Beyond 128 use $F(z)\le2/(3z)+4/(9z^2)$, from $|1+3iz-e^{3iz}|\le3z+2$. At $n=1024$ the resulting full radius is below $257.920q$. [Outward-rounded quadrature](triangular_window.py)

## Signed zeros and partial summation

The first 2,001,052 positive zeros are enclosed by the verified Odlyzko table. Above it there are 99,076,598 disjoint certified sign changes in 1,311 segments up to $V$. For a bracket with grid center $m/S$, $S=2^{14}$, half-width $r$, and left segment endpoint $a$, form the phase bin using the exact integer slope $\lfloor 2^{64}L/(2\pi S)\rfloor$ and modular multiplication. For $B$ bins the phase lies within $Lr+2\pi VS/2^{64}+\pi/B$ of the bin midpoint modulo $2\pi$. Evaluate sine on that entire interval before rounding its endpoints outwards in units of $2^{-20}$. The reciprocal weight is rounded down in units of $2^{-40}$. For each conjugate pair the additional normalized error is bounded by

$$
2(r/a^2+2^{-40})+1/a^2+1/(2a^3).
$$

The last two terms bound the difference between $2\operatorname{Re}(e^{iL\gamma}/\rho)$ and $2\sin(L\gamma)/\gamma$ by expanding $1/(1/2+i\gamma)$. Each zero pair missing from a segment costs $2/a$. Exact FLINT zero counts per segment determine how many are missing. The 192-bit run uses C integer accumulation with 32,768 bins and integer tables for the low zeros. The 224-bit run uses Python integer accumulation with 65,536 bins and direct Arb trigonometric enclosures for the low zeros. Both verify the original binary bracket hashes. [Phase sums](phase_brackets.py) · [Construction of the brackets](grid-bound.md) · [Low-zero certificate](zero-certificate.json)

For the conversion to $P$, anchor at $a=10^{28}$ with $\pi(a)=157589269275973410412739598$. Partial summation expresses $P-\operatorname{li}(t)$ as $\pi(a)-\operatorname{li}(a)+(\theta(t)-t)/L-(\theta(a)-a)/\log a+\int_a^t(\theta(v)-v)\,dv/(v\log^2v)$. For $v\ge2657$ use $D_\theta(v)=\sqrt v\log v(\log v-\log\log v)/(8\pi)$ to bound $|\theta(v)-v|$. The square prime powers at $t$ contribute $\theta(q)$, and the higher powers contribute between zero and $\sum_{j=3}^{132}t^{1/j}\log(t^{1/j})$. [Double-checked prime-count anchor](https://github.com/kimwalisch/primecount/blob/3933e97981319503b62d86cce3ebe8127fda0c21/doc/Records.md#a006880-records) · [Lee and Nosal, Theorem 1.2](https://arxiv.org/pdf/2312.05628#page=2)

Remove the main term $\sqrt v$ of the square prime powers throughout the integral. Its contribution is
$J=[\operatorname{li}(\sqrt v)-\sqrt v/\log\sqrt v]_a^t/2$.
The remaining absolute error from prime powers in this integral is at most $t^{1/4}/(8\pi)+3t^{1/3}/\log2$. To see this, bound the square-term error by $D_\theta(\sqrt v)\le v^{1/4}\log^2v/(32\pi)$. Bound all higher powers by $v^{1/3}\log^2v/\log2$ and integrate each bound against $1/(v\log^2v)$.

Finally $\left|\int_u^v(\psi(w)-w)\,dw\right|\le (v^{3/2}+u^{3/2})/4+3(v-u)\le(1/2+3/\sqrt u)v^{3/2}$ for $a\le u\le v$. The first inequality uses the integrated formula and the bound $\sum_\rho\gamma^{-2}<1/4$. Integration by parts against $1/(v\log^2v)$ gives a bound of $(1/2+3/\sqrt u)\sqrt v(3+4/\log u)/\log^2u$ on each piece $[u,v]$. The two pieces meet at $t/10^4$. Thus the conversion has the form

$$
P=K_\pi+(\psi(t)-t)/L+R,\qquad
K_\pi=\operatorname{li}(t)+\pi(a)-\operatorname{li}(a)-q/L-J .
$$

The computed interval for $R$ contains zero and is independent of the window. Its two sides include the anchor, square-power and integration errors above. The lower side also allows for the higher prime powers at the endpoint $t$. [Integrated explicit formula and reciprocal-square estimate](integrated-bound.md#bounding-the-primitive) · [Numerical conversion](triangular_window.py)

## A limit on absolute values in the zero sum

Consider any real integrable weight $k$ of bounded variation supported on $[-d_0,d_0]$, $d_0=1/20$, with $\int k=1$. Let $H_k(v)=\int_v^\infty k(u)\,du$. For an upper bound put $\sigma=1$, and for a lower bound put $\sigma=-1$. Require $E(v)=\sigma(H_k(v)-\boldsymbol1_{v\le0})\ge0$ away from zero. This condition makes the average of $\psi(te^u)$ a bound in the chosen direction, by applying the inequality to each prime power. There is no prime-power jump at $t$. The class includes signed weights with this cumulative inequality and allows different upper and lower weights. The result also holds for all nonnegative one-sided compact windows of bounded variation with $te^u\ge2$ on the support, with arbitrary widths.

Suppose the smoothed explicit formula is evaluated with exact phases through $V$. For each unknown signed zero charge the full individual modulus of its term. Translate the resulting endpoints to prime counts by adding an independent enclosure for $P-\psi(t)/L$ after division by $L$. This includes the ideal case in which the translation is known exactly. Every such enclosure, and every intersection of them, contains an explicit common interval.

To prove this, let $M(z)=\int k(u)e^{zu}\,du$, $A=\int E(v)e^v\,dv\ge0$ and $\kappa=e^{d_0/2}$. Integration by parts with the step at zero gives
$M(z)=1+\sigma z\int E(v)e^{zv}\,dv$. Thus $M(1)=1+\sigma A$ and $|M(\rho)-1|\le\kappa A|\rho|$. The outward main-term displacement in units of $q$ is $qA$. The displacement in the evaluated center from each known signed zero costs at most $\kappa A$. The trivial and constant terms cost at most $A$ in these units since $|\int kg-g(0)|\le e^{d_0}A\sup|g'|<A$ and $q>1$.

Write the unsmoothed truncated center as $C_V=t-\sum_{|\gamma|\le V}t^\rho/\rho+g(0)$, and $U_\sigma$ for the corresponding endpoint for $\psi(t)$. For an unknown zero its charge in units of $q$ is $|M(\rho)|/|\rho|\ge 1/|\rho|-\kappa A$. Sum this through height $b\ge V$, keeping the nonnegativity of the remaining charges. This proves

$$
\sigma(U_\sigma-C_V)/q\ \ge\
(q-1-2\kappa N(b))A + W(V,b),\qquad
W(V,b)=2\sum_{V<\gamma\le b}\frac{1}{\sqrt{1/4+\gamma^2}} .
$$

For a nonnegative one-sided $k$ of arbitrary width let $A=\int k(u)|e^u-1|\,du$. This again gives outward main-term displacement $qA$. For $u\ge0$, integrating the derivative gives $|e^{\rho u}-1|/|\rho|\le e^u-1$. For $u<0$ set $a=e^{u/2}$ and $r=|\rho|$. Integrating the derivative and bounding the two endpoints give

$$
\frac{|e^{\rho u}-1|}{r(1-e^u)}
\le \min\left(\frac2{1+a},\frac1{r(1-a)}\right)
\le 1+\frac1{2r}.
$$

The last inequality follows by splitting at $2r(1-a)=1+a$. Integrating against the nonnegative weight yields cost at most $(1+1/(2|\rho|))A$ per signed zero. Also $|g(u)-g(0)|\le|e^u-1|$ on the allowed support. For $u\ge-\log2$ integrate $|g'(v)|\le e^v$ between zero and $u$. For $u<-\log2$ use $te^u\ge2$ and $|g(u)-g(0)|\le-\tfrac12\log(3/4)<1/2\le1-e^u$. Thus the same lower bound holds with $2\kappa N(b)$ replaced by $2N(b)+\sum_{0<\gamma\le b}1/|\rho|$. The extra sum is at most $2N(1000)+N(b)/1000$, by splitting at height 1000. [Lean scalar and summation inequalities](FourthPowerWindow.lean)

Take $b=7.5\cdot10^{18}$. Equation (8) gives $1+2\kappa N(b)<0.995q$ and $1+2N(b)+2N(1000)+N(b)/1000<0.971q$. Partial summation of $1/\gamma$ gives the lower bound

$$
W(V,b)\ge
\frac{\big(\log^2(b/(2\pi))-\log^2(V/(2\pi))\big)/(2\pi)
-2d\big(\log b/b+(2\log V+1)/V\big)}
{\sqrt{1+1/(4V^2)}}.
$$

Put $P_V=K_\pi+(C_V-t)/L+R$, with the actual conversion error $R$ above. The computed bound gives $|R|<0.022s$. Every prime-count interval from this procedure therefore contains $[P_V-sW(V,b),P_V+sW(V,b)]$. Using outward bounds for both the zero sums and $R$, take the largest possible left endpoint and the smallest possible right endpoint, then round inwards. At $V=44{,}000{,}000$, $W(V,b)>236.19$, and the common interval contains the 24 stated squares. [Integer endpoints for both precisions](triangular-window.json) · [Lean proof of the finite sum inequality](FourthPowerWindow.lean)

Even if all zeros were evaluated through $V_0=3.5\cdot10^{18}$, the same bound gives $W(V_0,b)>10$. The shift $|P_{V_0}-P_V|$ is below $227s$, by applying the corresponding upper bound for $2\sum_{V<\gamma\le V_0}1/\gamma$. Over the resulting range of centers, $P_{V_0}-10s>0$ and $2\sqrt{P_{V_0}+10s}+1<20s$. The square immediately after the lower endpoint therefore falls inside the interval. Equation (8) gives at least 22,204,495,760,535,163,483 positive zeros through $V_0$. Treating any subset of these terms by their full moduli only widens an endpoint relative to using their exact phases. The same square thus survives intersections of bounds at any smaller cutoff, for the fixed actual phases at $V_0$. A signed estimate for the unknown zero sum or an independently computed prime-count residue would supply information outside this result. [Numerical inequalities](triangular_window.py) · [Lean square-spacing lemma](FourthPowerWindow.lean)

## Reproduction

The first command replays all analytic inequalities, interval rounding, modular checks and common-interval calculations from the two stored signed-sum enclosures. To regenerate those sums, supply the low table and the five binary bracket directories generated by the grid verifier. Both runs use python-flint 0.9.0. [Bracket generation and C build](grid-bound.md#reproduction)

~~~sh
python3 triangular_window.py
python3 triangular_window.py --zero-table work/zeros6.gz --library ./grid_signs.so \
  --bands work/band5 work/band16 work/band32 work/band44lo work/band44hi
~~~

From the pinned formal-conjectures checkout, run `lake env lean -DwarningAsError=true "$evidence_dir/FourthPowerWindow.lean"`. Lean verifies the finite sum and scalar inequalities, the square-spacing argument and the integer residue implication. The analytic estimates and the interval certificate are provided above.
