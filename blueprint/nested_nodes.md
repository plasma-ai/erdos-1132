# Blueprint: recurrent lower bounds for nested interpolation nodes

This document proves, in prose, the theorem that Comparator checks,
`Erdos1132.nested_unbounded_excess`, and states the second-question theorem
that the build also checks. The Lean proof follows the route of the Lean proof
outline below, which names the Lean declarations of each step. Sections 1–5
give a parallel written proof. It shares the gap obstruction of the Lean proof
but compares the densities of nested rows through their measures and ends by
summing over a geometric sequence of rows, where the Lean proof keeps two
retained endpoints and minimizes $\operatorname{count}(n)-cn$. The Lean
development is the proof of record. The argument is Plasma AI's, apart from
the inputs credited below.

Let $x_1,x_2,\ldots$ be distinct points of $[-1,1]$. Let $\lambda_n$ be the
Lebesgue function of the first $n$ nodes, and put $c_0=2/\pi$.

**First question.** The set of $x\in(-1,1)$ for which
$$
\limsup_{n\to\infty}\bigl(\lambda_n(x)-c_0\log n\bigr)=+\infty
$$
is comeager. In particular, the first question in the sequence formulation of
[Erdős Problem 1132](https://www.erdosproblems.com/1132) has an affirmative
answer with the absolute constant $C=0$. `Solution.lean` proves it as
[`Erdos1132.nested_unbounded_excess`](../Solution.lean#L20).

The local density estimate comes from
[Tao's Theorem 4.1](https://arxiv.org/html/2603.21453v3#S4.Thmtheorem1)
(version 3). Tao credits Nat Sothanaphan for the proof of part (i), which
supplies the normalization in (4.11).

Sections 2 and 3 use the local derivative and energy arguments in Sections 4
and 5 of the [version 9 Zenodo deposit](https://doi.org/10.5281/zenodo.22646508),
which lists its creator as Anonymous. The Lean archive supplies interpolation
definitions and estimates.

**Second question.** For Lebesgue-almost every $x\in(-1,1)$,
$$
\limsup_{n\to\infty}\frac{\lambda_n(x)}{\log n}\ge c_0.
$$
Theorem 1(ii) of the version 9 deposit proves the sharp bound for arbitrary
triangular arrays of distinct nodes in $[-1,1]$. Qiyuan Gu
[publicly claimed](https://www.erdosproblems.com/forum/thread/1132/proof-claims#proof-claim-259)
the result.

Earlier, Erdős and Vértesi proved qualitative almost-everywhere divergence
([1980, (3.1)](https://www.renyi.hu/~p_erdos/1981-03.pdf)) and a logarithmic
lower bound whose coefficient depends on the allowed exceptional measure
([1981, Theorem 2.1](https://www.renyi.hu/~p_erdos/1981-18.pdf)).

The Lean archive of the
[version 9 deposit](https://doi.org/10.5281/zenodo.22646508) already proves
both the nested ratio bound and the weaker nested additive benchmark with a
point- and sequence-dependent constant in
`checks/FormalConjecturesBridge.lean`. Here, taking row $n$ to be
$x_1,\ldots,x_n$ identifies its Lebesgue function with $\lambda_n$. The Lean
specialization
[`Erdos1132.nested_sharp_limsup`](../Erdos1132/SecondQuestion.lean#L31)
applies the vendored `ae_lebesgue_limsup` on Lebesgue measure restricted to
$(-1,1)$.

## Lean proof outline

1. Continuity and Baire category reduce the conclusion to ruling out an eventual
   logarithmic cap on an interior interval. Positive local node density supplies
   two endpoints from one prefix that remain in every later row.
   [`nested_unbounded_excess_iff_interval`](../Erdos1132/FinalAssembly.lean#L31) ·
   [`not_eventually_bounded_prefix`](../Erdos1132/NestedProof.lean#L24) ·
   [`exists_retained_interval`](../Erdos1132/PrefixNodes.lean#L61)
2. The difference of the local log potentials at heights $h$ and $2h$, after
   scaling, approximates the row density. Each added node contributes at most
   one to the row-size-scaled potential increment. For some fixed
   $\epsilon\in(0,1)$ and all large $n$, every subinterval of the retained
   interval has normalized mass in row $\lfloor(1+\epsilon)n\rfloor$ at most
   $5/4$ times its mass in row $n$.
   [`nested_density_comparison`](../Erdos1132/NestedDensity.lean#L61) ·
   [`nested_densityMass_comparison`](../Erdos1132/DensityMass.lean#L145)
3. Near-saturation of derivative jumps gives the lower gap-mass estimate for
   most gaps. An upper bound on total gap mass gives the upper-tail estimate.
   With retained endpoints, the gap packing bound then allows only $o(n)$
   insertions on the interval. Positive eventual node density forces linear
   increments on arbitrarily late rows by minimizing $\operatorname{count}(n)-cn$
   on a tail for a positive slope $c$ below the density lower bound.
   [`densityMass_le_pointsIn`](../Erdos1132/GapMassSum.lean#L27) ·
   [`critical_gap_statistics`](../Erdos1132/GapStatistics.lean#L72) ·
   [`not_nested_gap_statistics`](../Erdos1132/NestedGapObstruction.lean#L23) ·
   [`not_isLittleO_floor_increment`](../Erdos1132/GeometricGrowth.lean#L42)

## 1. Local density estimates for the first question

It suffices to rule out a fixed nondegenerate closed interval $I\subset(-1,1)$, a real constant $C$, and an eventual bound
$$
\lambda_n(x)\le \Lambda_n:=c_0\log n+C \qquad(x\in I). \tag{1}
$$
Indeed, for every integer $M\ge 1$ and $N\ge 2$, the union of the sets $\{\lambda_n>c_0\log n+M\}$ over $n\ge N$ is open. If it were not dense, its complement would contain an interval $I$ as in (1). The intersection of these countably many dense open unions is comeager, and Baire's theorem shows that it is dense.

Assume (1). In each row write $a_1<\cdots<a_n$ for its sorted nodes, $P_n(z)=\prod_{k=1}^n(z-a_k)$, and $S_n=\sum_{k=1}^n |P_n'(a_k)|^{-1}$. Put $\mu_n=n^{-1}\sum_k\delta_{a_k}$. Tao's Theorem 4.1(ii), (iv), with the normalization in his (4.11), supplies a local density $\rho_n$. On each fixed compact interval $J'\subset\operatorname{int}I$, the $\rho_n$ are bounded above and below by positive constants and have uniformly bounded Lipschitz constants. Uniformly on $J'$ one has
$$
\log(S_n|P_n(x+ih)|)=\pi nh\rho_n(x)+O(\log n+nh^3)
\qquad(h\ge \log n/n). \tag{2}
$$
Also, uniformly for intervals $B\subseteq J'$,
$$
\mu_n(B)=\int_B \rho_n(t)\,dt+O(n^{-1/4}). \tag{3}
$$
For (3), take $K=n^{1/4}$ in Tao's (4.9). Endpoint conventions can change the count by at most $2/n$. Integration against measures in (3) gives
$$
\frac1n\sum_k \phi_n(a_k)=\int \phi_n(t)\rho_n(t)\,dt+O(n^{-1/4}) \tag{4}
$$
for Lipschitz functions supported in $J'$ with uniformly bounded Lipschitz and supremum norms. To see this, integrate by parts on $J'$ and use (3) for the cumulative distribution beginning at its left endpoint. The integral of the absolute derivative of $\phi_n$ is uniformly bounded.

## 2. Local derivative bound and its equality case

Fix a compact subinterval $J'$ of $\operatorname{int}I$. Let $q$ be any row interpolant with real nodal values of absolute value at most one. For $x\in J'$, set
$$
L=n^{-1/5},\qquad H=n^{-2/5},\qquad
\omega=\pi n\rho_n(x)(1+n^{-1/10}).
$$
On the upper edge of the rectangle $|\operatorname{Re}z-x|\le L$, $0\le\operatorname{Im}z\le H$, the interpolation formula gives
$$
|q(z)|\le S_n|P_n(z)|/H
\le \Lambda_n e^{\omega H}.
$$
Here (2) may be applied on a slightly larger fixed compact interval. The surplus between $\omega H$ and $\pi n H\rho_n(x)$ has order $n^{1/2}$, which dominates the $O(nHL+\log n+nH^3)$ error. On the lower edge, $|q|\le\Lambda_n$. On the vertical sides, $|q|\le\Lambda_n e^{Bn}$ for a uniform $B>0$. For example, rescale $I$ to $[-1,1]$ and expand $q$ in the Chebyshev basis. Each coefficient has absolute value at most $2\Lambda_n$ by cosine orthogonality, and the Chebyshev recurrence bounds basis polynomials exponentially in their degrees on a fixed complex disk containing the rectangles. Enlarge $B$ to absorb the number of terms.

The function $(q(z)/\Lambda_n)e^{i\omega(z-x)}$ has modulus at most one on the horizontal edges. Multiply it by
$$
\exp\!\left(-2Bn\left[e^{(z-x-L)/H}+e^{(-z+x-L)/H}\right]\right).
$$
The real part of $2Bn[e^{(z-x-L)/H}+e^{(-z+x-L)/H}]$ is nonnegative on the rectangle and at least $Bn$ on its vertical edges, since $\cos(\operatorname{Im}z/H)\ge 1/2$ there. So the multiplier has modulus at most one on the rectangle and at most $e^{-Bn}$ on the vertical edges. The maximum modulus principle and reflection across the real axis therefore give
$$
|q(x+u+iv)|\le \Lambda_n(1+n^{-10})e^{\omega|v|}
\qquad (|u|\le L/2,\ |v|\le H) \tag{5}
$$
for all sufficiently large $n$. In fact the additional factor from removing the multiplier is at most $\exp(4Bn e^{-L/(2H)})$.

Write $F(t)=q(x+t/\omega)/[\Lambda_n(1+n^{-10})]$. It is real on the real axis and satisfies $|F(u+iv)|\le e^{|v|}$ on a disk of radius comparable to $n^{3/5}$. If a holomorphic $F$ obeys this bound on the disk $|z|\le R$ for $R=m\pi$, $m$ a positive integer, integrate $F(z)/(z^2\cos z)$ on its circumference. Uniformly there, $e^{|\operatorname{Im}z|}\le 8|\cos z|$. For $|\operatorname{Im}z|\ge 1$ use $|\cos z|\ge \sinh|\operatorname{Im}z|$. Otherwise $\big||\operatorname{Re}z|-R\big|\le 1/R$, so $|\cos z|\ge|\cos(\operatorname{Re}z)|\ge 1/2$. The residue theorem gives, with $t_j=(j+1/2)\pi$,
$$
F'(0)=\sum_{|t_j|<R}\frac{(-1)^jF(t_j)}{t_j^2}+O(R^{-1}). \tag{6}
$$
Applying (6) to $\sin z$ shows $\sum_{j\in\mathbb Z}t_j^{-2}=1$. Applying (6) to the rescaled $q$ on a circle of radius comparable to $n^{3/5}$, and undoing the normalization, yields
$$
|q'(x)|\le \pi n\rho_n(x)(\Lambda_n+o(1)). \tag{7}
$$
All errors here are uniform in $x$ and $q$ on the fixed compact interval.

The same formula gives rigidity. If $F$ is entire, real on $\mathbb R$, obeys
$|F(u+iv)|\le e^{|v|}$, and $F'(0)=1$, equality in the infinite sum forces
$F(t_j)=(-1)^j$ for all $j$. The quotient $(F-\sin)/\cos$ is then entire and is
bounded uniformly on the circles $R=m\pi$ by the same circle estimate. The
maximum modulus principle and Liouville's theorem show it is constant. If
$F(0)=0$, that constant is zero, so $F(z)=\sin z$.

## 3. Most derivative jumps nearly saturate the bound

Fix an arbitrary nondegenerate compact interval $J\subset\operatorname{int}I$. Choose a nonnegative smooth $f$ supported in a slightly larger compact subinterval of $\operatorname{int}I$ with $f>0$ on $J$. Put $b_k=f(a_k)/\rho_n(a_k)$ on the support and $b_k=0$ elsewhere. Let
$$
\nu_k=\frac{1}{S_n|P_n'(a_k)|},\qquad
D_k=\lambda_n'(a_k+)-\lambda_n'(a_k-)
=2\sum_{j\ne k}\frac{\nu_j}{\nu_k|a_j-a_k|}.
$$
The jump identity follows by differentiating the absolute values of the cardinal polynomials at a node. Every cardinal polynomial except the one indexed by $k$ vanishes simply there. The $k$-th cardinal polynomial equals one and has no derivative jump. On each side of a node $\lambda_n$ agrees with a polynomial with nodal values in $\{-1,1\}$, obtained by retaining the signs of the cardinal polynomials from that side. This also holds on the exterior pieces. By (7),
$$
0\le d_k:=\frac{D_k}{2\pi n\rho_n(a_k)}\le\Lambda_n+o(1)
$$
on the support of $f$.

We prove the matching weighted lower bound. The function $K_n(t)=(t^2+n^{-2})^{-1/2}$ is positive definite. Indeed it is the integral of $e^{-s t^2}$ against the positive weight $\pi^{-1/2}s^{-1/2}e^{-s/n^2}ds$, and the Gaussian has nonnegative Fourier transform. Write $\sigma_n=n^{-1}\sum_k b_k\delta_{a_k}$. The energy of $\sigma_n-f\,dt$ for $K_n$ is nonnegative, so
$$
\iint K_n(t-u)\,d\sigma_n(t)d\sigma_n(u)
\ge 2\int (K_n*f)\,d\sigma_n-\int (K_n*f)f.
$$
Uniformly on $[-1,1]$, $K_n*f=2(\log n)f+O(1)$. This follows by subtracting $f(t)$ in the convolution over $|t-u|\le 1$, using the Lipschitz bound there, and integrating the bounded remainder for $|t-u|>1$. The mass of $\sigma_n$ is bounded. By (4) applied to $f^2/\rho_n$, extended by zero off the support, $\int f\,d\sigma_n=\int f^2+O(n^{-1/4})$. Thus the energy on the left is at least $2(\log n)\int f^2-O(1)$. Its diagonal part is $n^{-1}\sum_k b_k^2=O(1)$, and $K_n(t)\le 1/|t|$ off the diagonal. We obtain
$$
\frac1{n^2}\sum_{k\ne j}\frac{b_k b_j}{|a_k-a_j|}
\ge 2(\log n)\int f^2-O(1). \tag{8}
$$
Set $w_k=f(a_k)^2/(n\rho_n(a_k))$ on the support and zero elsewhere. The jump formula and the inequality $b_k^2\nu_j/\nu_k+b_j^2\nu_k/\nu_j\ge 2b_k b_j$ show
$$
\sum_k w_k d_k \ge \frac1{\pi n^2}\sum_{k\ne j}\frac{b_k b_j}{|a_k-a_j|}
\ge c_0(\log n)\int f^2-O(1).
$$
Terms with zero $w_k$ are omitted. By (4), $\sum_k w_k=\int f^2+O(n^{-1/4})$. Consequently $\sum_k w_k(\Lambda_n+1-d_k)=O(1)$, with all summands nonnegative for large $n$. Since $w_k\gg 1/n$ on $J$, all but $O(n/\sqrt{\log n})$ nodes of $J$ satisfy $d_k\ge \Lambda_n+1-\sqrt{\log n}$. Call such nodes good. At a good node, both the right derivative and the negative of the left derivative are $\pi n\rho_n(a_k)\Lambda_n(1+o(1))$, uniformly. This follows from the jump identity, since their sum is $2\pi n\rho_n(a_k)d_k$, and each is at most $\pi n\rho_n(a_k)(\Lambda_n+o(1))$ by (7).

## 4. Almost all gaps have normalized length near one

Consider the consecutive gaps whose endpoints are both in $J$. A gap $[a_k,a_{k+1}]$ with a good left endpoint satisfies
$$
n\int_{a_k}^{a_{k+1}}\rho_n(t)\,dt\ge 1-o(1) \tag{9}
$$
uniformly. Otherwise, for some $\delta>0$ we can take a sequence of such gaps of normalized mass at most $1-\delta$. Their lengths are $O(1/n)$ by the positive lower bound for $\rho_n$. Let $q$ be the right polynomial piece at $a_k$. Use (5) with $x=a_k$ to rescale $q$ to $F_n$. As $n\to\infty$, $F_n(0)\to0$ because $q(a_k)=1$, and $F_n'(0)\to 1$ by the good-node property. By the holomorphic compactness theorem, on a subsequence $F_n$ converges locally uniformly to an entire $F$ obeying the bound in Section 2. Thus $F=\sin$. By the Lipschitz bound on $\rho_n$, the length $\tau_n=\omega(a_{k+1}-a_k)$ satisfies $\tau_n\le \pi(1-\delta/2)$ for large $n$. Also $F_n(\tau_n)=F_n(0)$ because the polynomial is the Lebesgue function on the gap and both endpoint values equal one. A subsequential limit $\tau>0$ would give $\sin\tau=0$ with $0<\tau<\pi$. If the limit is zero, the derivatives converge uniformly to $\cos t$ on a neighborhood of zero, so $F_n'>0$ between zero and $\tau_n$ for large $n$, again impossible. This proves (9).

Let $G_n$ count the gaps with both endpoints in $J$, and let $s_g=n\int_g\rho_n$ be each normalized mass. Equation (3) gives $G_n=n\int_J\rho_n+o(n)$. The gaps have disjoint interiors and their masses sum to at most $n\int_J\rho_n=G_n+o(n)$. By (9) and the count of good nodes, $\sum_g (1-s_g)_+=o(n)$. It follows that
$$
\sum_g (s_g-1)_+=o(n). \tag{10}
$$
In particular, gaps with $s_g>11/10$ have both count $o(n)$ and total length $o(1)$, since $s_g\le 11(s_g-1)$ for such gaps. Gaps with $s_g<9/10$ have count $o(n)$. The two intervals between the endpoints of $J$ and the first and last nodes in $J$ have total length $o(1)$. In fact (3) and the uniform density lower bound force a node eventually in every fixed subinterval of $J$ abutting either endpoint.

## 5. Nested rows cannot keep these gap lengths

Take $m=\lfloor(1+\epsilon)n\rfloor$, where a fixed $\epsilon>0$ will be chosen small. Because the nodes are nested, $|\mu_m(B)-\mu_n(B)|\le\epsilon$ on any interval $B$: the probability measure $\mu_m$ is $(n/m)\mu_n$ plus a positive measure of mass $1-n/m$. For $x\in J$ use $B=[x-r,x+r]$ inside a slightly larger fixed compact interior interval, with $r=\sqrt{\epsilon}$. From (3) and the Lipschitz bounds,
$$
|\rho_m(x)-\rho_n(x)|\le O(r)+O(\epsilon/r)+o(1)
=O(\sqrt\epsilon)+o(1)
$$
uniformly for $x\in J$, with the limit taken at fixed $\epsilon$. The constant is independent of small $\epsilon$. Since $\inf_J\rho_n$ has a uniform positive lower bound, choose $\epsilon\in(0,1)$ so small that for all sufficiently large $n$,
$$
m\rho_m(x)\le \frac54 n\rho_n(x)\qquad(x\in J). \tag{11}
$$

Call an old gap short if $n\int_g\rho_n\le 11/10$. Call a new gap in $J$
acceptable if $m\int_g\rho_m\ge 9/10$. By (11), the new mass of a short old gap
is at most $11/8<18/10$. It contains at most one acceptable new gap. If $k$ new
nodes lie inside it, its $k+1$ new subgaps thus include at least $k$
unacceptable gaps. By Section 4, the latter have total count $o(m)=o(n)$, so
only $o(n)$ insertions occur in short old gaps.

The old gaps which are not short and the two boundary intervals in $J$ have
$o(n)$ components and total length $o(1)$ by Section 4. Inside each such
interval containing $k$ inserted nodes, there are at least $k-1$ new gaps
between these nodes. These gaps are counted at most once across the disjoint
interiors. An acceptable gap has length $\gg 1/m$ by the upper bound for
$\rho_m$, so only $o(m)$ acceptable gaps fit in the total length. The
unacceptable gaps also have count $o(m)$. Allowing one extra node for each
component gives $o(n)$ insertions in this part of $J$ as well. Old interval
endpoints which are nodes cannot themselves be insertions. Any insertion at one
of the two endpoints of $J$ can either be included in its boundary interval or
counted separately, at cost at most two.

We have proved
$$
\#\{x_k\in J:n<k\le \lfloor(1+\epsilon)n\rfloor\}=o(n). \tag{12}
$$
Now choose a sufficiently large starting value and let $n_{j+1}=\lfloor(1+\epsilon)n_j\rfloor$. The ratios are at least $1+\epsilon/2$. Summing (12) along this geometric ladder shows $\#\{k\le n_j:x_k\in J\}=o(n_j)$. Indeed, after any fixed stage beyond which the errors are bounded by $\eta n_i$, the remaining sum is bounded by a constant times $\eta n_j$, and the initial count divided by $n_j$ tends to zero. Let $\eta\downarrow0$. But (3) and the positive lower bound for $\rho_{n_j}$ show that $J$ contains $\gg n_j$ nodes. This contradiction rules out (1) and proves the theorem.
