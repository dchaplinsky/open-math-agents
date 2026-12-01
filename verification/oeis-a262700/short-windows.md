# Square hits in short intervals of fourth-power inputs

Write $P_n=\pi(n^4)$ and $s_n=\sqrt{P_n}$. A square hit means that $s_n$ is an integer. The finite computations below use verified prime-count bounds. The estimates for arbitrarily large inputs use the classical Riemann hypothesis in the explicit formula. The certification of that theorem and independent checks of its statement are public. The analytic deductions on this page are written proofs. [RH certification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Independent verification](https://math.mit.edu/~drew/shortgrh/)

## Finite curvature

For every integer $2\le n\le56{,}232$,
$$
  0.018664816\ \le\ s_{n+2}-2s_{n+1}+s_n\ \le\ 0.670555557 .
$$
Thus the successive differences $s_{n+1}-s_n$ strictly increase through input 56,234. Three consecutive square hits would give an integer strictly between zero and one. More generally, no straight line can pass through three distinct points $(n,s_n)$ in this range. For $a<b<c$, the slope from $a$ to $b$ is the average of earlier successive differences, each strictly below every difference averaged in the slope from $b$ to $c$. [Lean obstruction for three square counts](ShortWindows.lean) · [Finite verifier](short_windows.py)

Through input 9,999 we use recorded exact prime counts. From 10,000 through 56,234 we intersect the weighted-prime and Chebyshev enclosures derived from Büthe's dyadic tables. Their domain begins at $10^{16}=10{,}000^4$. For any resulting count interval $[A_n,B_n]$ put $Q=10^9$, $u_n=\lfloor\sqrt{Q^2 A_n}\rfloor$ and $v_n=\lceil\sqrt{Q^2 B_n}\rceil$. The lower second-difference numerator is $u_n+u_{n+2}-2v_{n+1}$ and the upper one is $v_n+v_{n+2}-2u_{n+1}$. The minimum lower numerator among 56,231 triples is 18,664,816 at 47,570. The maximum upper numerator is 670,555,557 at 3. These are bounds on the true differences. Independent runs at 128 and 224 bits gave identical integer endpoints at every input. One used libprimecount and FLINT integer roots, the other a segmented sieve and integer bisection. [Prime-count enclosures and primitive bound](power-windows.md) · [Büthe, Tables 1 and 2](https://arxiv.org/pdf/1511.02032) · [Exact counts through 10,000](README.md#square-counts-through-input-10000)

The same root intervals give a distance guarantee wherever a window begins in this finite range. Every six consecutive inputs include one for which $s_n$ is at least $1/8$ from every integer. Every 28 include one at distance at least $1/4$. Every 101 include two consecutive such inputs and every 136 include three consecutive such inputs at distance at least $1/4$. To check them, compute the minimum distance from each scaled interval to a multiple of $Q$, mark the starts of qualifying runs, and bound the gap between successive starts with the endpoints included. A root at least $1/4$ from all integers puts the actual prime count at least $s_n/2-1/16$ away from every square. [Distance calculation](short_windows.py) · [Lean square-distance inequality](ShortWindows.lean)

For each step $h$ in $\{1,3,4,6,8\}$, every three inputs $n,n+h,n+2h$ in $[2,56{,}234]$ include a nonsquare prime count. In the exhaustive list of 4,485 candidate inputs there are zero triples of steps 1, 3, 4 and 6. With step 8 there are 26 triples. The enclosures and exact counts exclude at least one member of each. The last outstanding triple was 28,303, 28,311 and 28,319. Its middle input gives
$$
  \pi(28{,}311^4)=16{,}069{,}552{,}088{,}439{,}200
      =126{,}765{,}737^2+11{,}286{,}031,
$$
strictly between consecutive squares. The Gourdon and Deleglise–Rivat algorithms gave the same exact count. This argument allows an isolated hit beyond the verified contiguous range. [Candidate list](power-window-candidates.csv) · [Exact counts](power-window-exact.csv) · [Contiguous range proof](power-windows.md)

The first neighboring pair still open in this ledger starts at 29,305. Thus for every $2\le n\le29{,}304$ at least one of $P_n,P_{n+1}$ is a nonsquare. [Inputs and exact counts](power-window-exact.csv)

The full interval calculation can be reproduced by either command.

~~~sh
python3 short_windows.py --library /path/to/libprimecount.so.9.1 --bits 128
python3 short_windows.py --bits 224
~~~

## Distribution in every sufficiently long short interval

Let $X$ be a large integer, $L=\log X$, and $I$ any $H$ consecutive integers in $(X,2X]$. Write $D(I)$ for the largest difference in absolute value between the observed fraction of $\{s_n\}$ in a circle arc and its length. Uniformly in the location of $I$,
$$
 D(I)\ll L^{-1/6}+L^{1/4}/H+(L^3/H)^{1/3}.
$$
In particular every interval with $H/L^3\to\infty$ has equidistributed fractional parts. For any fixed $0<a<b<1$, the proportion of inputs in each such interval for which $a<\min_m|P_n-m^2|/s_n<b$ tends uniformly to $b-a$. Indeed, checking the two integers on either side of $s_n$ shows that the normalized distance differs from twice the distance of $s_n$ to the nearest integer by at most $1/s_n$.

Use the smooth center $f=\sqrt{C_T}$ with $T=X/L^2$. The earlier explicit-formula estimate gives positive curvature $cL^{-1/2}\le f''(y)\le C L^{-1/2}$ throughout the block and total squared error $\sum_{X<n\le2X}(s_n-f(n))^2\ll L^3$. On $I$ denote that sum by $E_I$. The second derivative test at frequency $k\ge1$ bounds the normalized exponential sum for $f$ by $O(k^{1/2}L^{-1/4}+L^{1/4}/(H\sqrt k))$. In the Erdős–Turán inequality take frequencies through $\lfloor L^{1/6}\rfloor$. This gives $O(L^{-1/6}+L^{1/4}/H)$ for the smooth discrepancy, uniformly over arcs. Enlarging or shrinking an arc by $\eta$ at each end transfers the estimate to $s_n$ at a cost $O(\eta+E_I/(H\eta^2))$. Taking $\eta=(E_I/H)^{1/3}$ proves the stated inequality. Zero error transfers directly and a bound exceeding one is immediate. [Sampled error and curvature](pair-count.md#nearby-triples-of-square-hits) · [Robert, second derivative test](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Montgomery and Vaughan, Theorem F.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

There is a single set of $O(L^{7/2})$ starting inputs in the block outside which
$$
 D(I)\ll L^{-1/6}+L^{1/4}/H
$$
holds simultaneously for every admissible length. Mark starts that have any rightward interval of average squared error above $L^{-1/2}$. At the least marked start take a witnessing interval, discard the marked starts inside it, and repeat. These disjoint intervals cover the marked starts. Their total length is at most $L^{1/2}$ times the total squared error. The preceding transfer bound applies to each interval starting at an unmarked input. [Lean proof of the finite maximal inequality](ShortWindows.lean)

The $L^{1/4}$ scale in this last statement is necessary for a bound uniform outside a polylogarithmic set. When $H=o(L^{1/4})$, at least $cX/\sqrt L$ different starts have all $H$ fractional parts in a circle arc of length $o(1)$. To see this, take the points $u$ where $f'(u)$ is an integer $k$, omitting the end margins of width $H+2$. Positive curvature gives order $X/\sqrt L$ such points and separates them by order $\sqrt L$. On the $H$ integers starting at $\lceil u\rceil$, the function $f(y)-ky$ varies from its value at $u$ by $O((H+1)^2/\sqrt L)$. At most $O(L^5)$ integer inputs have approximation error greater than $L^{-1}$. The windows about the selected points are disjoint, so deleting those that meet an exceptional input still leaves the asserted number. The containing arcs may depend on the start.

## A long run of misses near every sufficiently large input

There exist absolute constants $c,C>0$ such that, for every sufficiently large integer $N$, the next $C(\log N)^{7/2}$ inputs contain at least $c(\log N)^{1/4}$ consecutive integers $n$ for which
$$
 \min_{m\ge1}|P_n-m^2|\ \ge\ \tfrac34 s_n-1 .
$$
There are runs of the same order of length inside any prescribed arc of fixed positive length for $\{s_n\}$, with constants depending on its length. The location guarantee holds even with the starting input chosen in advance.

Take $X=N$, $R=L^{1/4}$. Select $u$ with $f'(u)=k\in\mathbb Z$ and put $G(y)=f(y)-ky$. For $R\le t\le KR$ the function $G(u+t)$ is increasing at rate at most $CK/R$. Its total increase on that interval is at least $c(K^2-1)/2$ by integrating the lower bound on $f''$ from $u$. Fix $K$ large enough for an increase exceeding two. An integer translate of the middle half of any prescribed circle arc of length $a\le1/2$ then has a real preimage of length at least $c_1 aR$. Since $k$ is integral this gives consecutive integer arguments with the desired smooth phases. If all errors in this neighborhood are at most $a/8$, the true phases lie inside the prescribed arc. Distinct neighborhoods are disjoint for large $N$, since successive $u$'s are order $\sqrt L$ apart. Globally at most $O(L^3/a^2)$ inputs have larger errors. An interval of length $C_1L^{7/2}/a^2$ contains more full neighborhoods than that if $C_1$ is sufficiently large. One clean neighborhood works for every arc of that length. Take $[3/8,5/8]$ to obtain the displayed square-distance bound. This proof also works for shrinking $a$ as long as $aR$ exceeds a sufficiently large absolute constant.

## A necessary prime fluctuation for three hits

Write $W_n=(\psi(n^4)-n^4)/n^2$, where $\psi(t)=\sum_{p^j\le t}\log p$. For any fixed positive integer $h$, a triple of square hits at $n,n+h,n+2h$ forces
$$
 \max_{j=0,1,2}W_{n+jh}-\min_{j=0,1,2}W_{n+jh}
 \ \ge\ 2h^2-O_h(1/\log n).
$$
This gives a test in terms of actual neighboring values of $\psi$, including at inputs beyond the finite table.

Put $t=n^4$, $V=\log t$, $F(n)=\sqrt{\operatorname{li}(t)}$ and $\alpha(n)=\sqrt t/(2F(n)V)$. Partial summation gives
$$
 s_n=F(n)+\alpha(n)(W_n-1)+O(V^{-3/2}).
$$
Indeed $\theta(t)=\psi(t)-\sqrt t+O(t^{1/3}\log^2(2t))$. The primitive of $\theta(v)-v$ from 2 to $t$ is $O(t^{3/2})$ by the integrated explicit formula and the prime-power correction. Integration by parts in partial summation gives $\pi(t)-\operatorname{li}(t)=(\psi(t)-t-\sqrt t)/V+O(\sqrt t/V^2)$. The quadratic remainder on taking its square root is $O(V^{7/2}/\sqrt t)$ by the RH bound $W_n=O(V^2)$. [Explicit formula and passage to square roots](pair-count.md#a-power-saving-for-equal-inputs)

Write $\Delta_h^2 v_n=v_{n+2h}-2v_{n+h}+v_n$. The differentiated logarithmic integral gives $F''(n)/\alpha(n)=4+O(1/V)$, $F'''(n)=O(1/(nV^{3/2}))$, $\alpha(n)\sim1/(2\sqrt V)$, and $\alpha'(n)=O(1/(nV^{3/2}))$. At a triple the number $k=\Delta_h^2s_n$ is an integer. Taking second differences, then dividing by $\alpha(n)$, gives
$$
 \Delta_h^2 W_n=k/\alpha(n)-4h^2+O_h(1/V).
$$
For $k=0$ its absolute value is at least $4h^2-O_h(1/V)$. For $k\ne0$ it is eventually larger than $4h^2$. Any three real values have absolute second difference at most twice their range. This proves the claimed necessary fluctuation.

## Which step sizes could support three hits?

On $X<n\le2X$ put $L=\log X$ and let $a,b$ be the consecutive positive gaps of a triple. There is an absolute $c>0$ such that at most $O(L^4)$ triples of square hits in the block satisfy
$$
  \frac{ab(a+b)}{\gcd(a,b)}\le c\sqrt L.
$$
For equal gaps $a=b=h$, this permits every step up to a constant times $L^{1/4}$. In the subrange $h\ge H_0\ge1$ the total number of these equally spaced triples is $O(L^4/H_0^3)$.

Indeed the weighted second difference $b s_n-(a+b)s_{n+a}+a s_{n+a+b}$ at three hits is an integer multiple of $\gcd(a,b)$. For the smooth center its value is $ab(a+b)f''(\xi)/2$ for an intermediate $\xi$. The gap condition puts this positive value at most halfway to the next multiple. At least one of the three absolute sample errors is therefore $\gg ab/\sqrt L$. For fixed gaps there are at most $O(L^4/(a^2b^2))$ triples by the total squared error, since each exceptional input can belong to at most three triples with those gaps. Summing $a^{-2}b^{-2}$, or summing $h^{-4}$ from $H_0$ in the equal-gap case, proves both conclusions. [Earlier triple estimate and the sampled center](pair-count.md#nearby-triples-of-square-hits)

There is a different bound for gaps near or above this scale. Write $d$ for the distance of $h^2/\sqrt L$ to the nearest integer. If $d>0$ and $d\ge C h^2/L^{3/2}$ with $C$ sufficiently large, at most $O(L^3/d^2)$ starts give three square hits of step $h$ within the block. Indeed $f''(y)=L^{-1/2}+O(L^{-3/2})$ uniformly there by the differentiated center estimate. Two integrations put $\Delta_h^2 f(n)$ within $O(h^2/L^{3/2})$ of $h^2/\sqrt L$. At a triple the three errors must therefore include one of size at least $d/8$. In particular for $h=\lfloor t L^{1/4}\rfloor$ with fixed $t>0$ and $t^2\notin\mathbb Z$, the bound is $O_t(L^3)$. [Finite second-difference obstruction](ShortWindows.lean)
