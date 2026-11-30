# The shape of square hits after division by their input

Set $P_n=\pi(n^4)$ and $z_n=\sqrt{P_n}/n$. There is one set $E$ of integers with $\#(E\cap[2,X])=O((\log(2X))^7)$ such that the secant slopes of $z_n$ strictly decrease on the remaining inputs. In particular, if $u<v<w$ are three retained inputs with square counts, then

$$
\frac{m_v/v-m_u/u}{v-u}>
\frac{m_w/w-m_v/v}{w-v},\qquad m_n=\sqrt{P_n}.
$$

This applies to arbitrary factorizations of the three roots and inputs. For any convex real function $h$ on $[2,\infty)$, at most two retained inputs can satisfy $m_n=n h(n)$. Three points of equality would force the middle ordinate to lie strictly above the chord for $z$ and at or below it for $h$. In particular the same exceptional set works simultaneously for every real $A,B$ in $m=An^2+Bn$. The argument uses the classical Riemann hypothesis in the explicit-formula approximation. It is a written analytic proof. The step that separates rational ordinates has a Lean kernel proof. [RH verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Formal rational spacing](ReducedSlopes.lean)

## Curvature and exceptional inputs

Put $L=\log X$ for an integer $X$ tending to infinity. On $X<n\le2X$ take the smooth center $f_T$ from the explicit formula with $T=X/L^2$. The sampled estimate is

$$
\sum_{X<n\le2X}|\sqrt{P_n}-f_T(n)|^2\ll L^3.
$$

Write $g(y)=f_T(y)/y=yh_T(\log y)$ and $B(u)=e^{-4u}\operatorname{li}(e^{4u})$. The same explicit-formula estimates bound the first two derivatives and the value of $h_T(u)-\sqrt{B(u)}$ by $O(L^{-5/2})$. The identity $B'=1/u-4B$ and the expansion $B=1/(4u)+1/(16u^2)+1/(32u^3)+O(u^{-4})$ give $(\sqrt B)'=-1/(4u^{3/2})+O(u^{-5/2})$ and $(\sqrt B)''=O(u^{-5/2})$. Hence $g''(y)=(h_T'+h_T'')/y$. There are absolute constants $c,C>0$ such that throughout this block

$$
 c\lambda\le-g''(y)\le C\lambda,\qquad\lambda=(XL^{3/2})^{-1}.
$$

Dividing the sampled squared error by $n^2$ bounds $\sum|z_n-g(n)|^2$ by $O(L^3/X^2)$. Remove those inputs for which $|z_n-g(n)|>c\lambda/8$. There are at most $O(L^6)$ of them on the block. [Sample estimate and derivative bounds for the same center](pair-count.md#nearby-triples-of-square-hits)

For a retained triple write $a=v-u$, $b=w-v$ and $\Delta_z=bz_u-(a+b)z_v+az_w$. The second divided-difference formula gives $\Delta_g=ab(a+b)g''(\xi)/2$ for some $u<\xi<w$. Approximation changes this by at most $c\lambda(a+b)/4$. Since $ab\ge1$, there are absolute positive constants $c_1,C_1$ with

$$
c_1\lambda ab(a+b)\le-\Delta_z\le C_1\lambda ab(a+b).
$$

To obtain a single exceptional set, take the union of the removed inputs for blocks starting at $2^j$ and $3\cdot2^{j-1}$, and include a finite initial segment. Each dyadic block meets only a bounded number of these enlarged families of intervals. Thus $E$ contains $O((\log X)^6)$ points per dyadic block and $O((\log(2X))^7)$ up to $X$. Consecutive retained integers at height $n$ have gaps $O((\log n)^6)$, since the total removed between $n$ and $2n$ satisfies that bound. Every three consecutive retained integers therefore fit inside one of the tested intervals once $n$ is large. Indeed the largest block start strictly less than their first input $u$ is at least $2u/3$, and their last input is below $4u/3$. The displayed strict sign makes successive secant slopes strictly decrease. Slopes across longer gaps are weighted averages of consecutive slopes. This proves strict concavity on the full retained set.

## How large must the denominators be?

At a square hit write $m_n/n=p_n/q_n$ in lowest terms, with $p_n,q_n>0$. On a block $X<n\le2X$ remove its $O(L^6)$ exceptional inputs as above. For three remaining hits, $D=\operatorname{lcm}(q_u,q_v,q_w)$ clears all denominators in $\Delta_z$. Since $D\Delta_z$ is a nonzero integer, the preceding bound gives

$$
D\,(v-u)(w-v)(w-u)\gg X(\log X)^{3/2}.
$$

For any integer $Q\ge1$, the number of hits in the block with $q_n\le Q$ is consequently

$$
O\!\left(QX^{2/3}/\sqrt{\log X}+(\log X)^6\right).
$$

Indeed $D\le Q^3$ for such a triple. Partition the block into intervals of length less than a sufficiently small constant times $X^{1/3}\sqrt L/Q$. Each contains at most two retained hits. If this length is below one, the trivial bound $X$ suffices. If all denominators divide one given integer $B$, the same argument replaces $Q$ by $B^{1/3}$ because $D\le B$. In particular this gives $O(X^{2/3}/\sqrt{\log X})$ hits on a large block for which $n$ divides $m_n$. These estimates allow individual square hits at arbitrarily large inputs. [Lean proof of denominator clearing and determinant spacing](ReducedSlopes.lean)
