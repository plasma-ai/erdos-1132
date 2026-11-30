# Blueprint: sublogarithmic excess for nested interpolation nodes

This document proves, in prose, a strengthening of the theorem that
Comparator checks. It extends the written proof in `nested_nodes.md` and is
outside the Lean development and the Comparator selection. The argument is
Plasma AI's.

For any fixed positive sequence $w_n=o(\log n)$ and every nested sequence of
distinct interpolation nodes in $[-1,1]$, a comeager set of $x\in(-1,1)$
satisfies

$$
\limsup_{n\to\infty}\frac{\lambda_n(x)-(2/\pi)\log n}{w_n}=+\infty.
$$

Use the [parallel written proof](nested_nodes.md),
allowing its hypothetical eventual upper bound on an interval to be
$\Lambda_n=(2/\pi)\log n+Mw_n$, with a fixed positive integer $M$. Sections 1
and 2 apply with this bound since $\Lambda_n=O(\log n)$. The energy estimate in
Section 3 is unchanged and gives

$$
\sum_k w_k^{\mathrm{test}}(\Lambda_n+1-d_k)=O(1+w_n),
$$

where $w_k^{\mathrm{test}}$ is the test weight denoted $w_k$ in that proof. The
summands are nonnegative and $w_k^{\mathrm{test}}\gg 1/n$ on the interior
interval. Put $\theta_n=\sqrt{(1+w_n)\log n}$. The number of nodes there with
$d_k<\Lambda_n+1-\theta_n$ is $O(n(1+w_n)/\theta_n)=o(n)$. Since
$\theta_n=o(\log n)$, the
right derivative and the negative of the left derivative at each remaining
node $a_k$ are both $\pi n\rho_n(a_k)\Lambda_n(1+o(1))$, uniformly as in the
nested proof.

Sections 4 and 5 only use that relative saturation and the $o(n)$ count of
exceptions. They rule out the hypothetical eventual bound on any nondegenerate
interval. The open sets $\bigcup_{n\ge N}\{x:\lambda_n(x)>(2/\pi)\log n+Mw_n\}$
are therefore dense for every $M,N$, so their intersection is comeager, and
dense by Baire's theorem.
