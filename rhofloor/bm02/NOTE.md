# Sharp square extraction after degree erasure

Let a Track 12 circuit compute binary square matrix multiplication of side $n$
using $m$ AND gates. Count wire classes modulo degree at most two by $t$.
For a program of semantic degree at most three this is the dimension of the
span of the cubic parts. It can be much smaller than the number of cubic wires.

Track 12 makes all wires quadratic or lower on one linear subspace of
codimension at most $2t$. This also holds at unbounded degree under its
affine-stepped hypothesis. A structure-preserving translation lets Track 19
use **that same subspace**. Its polarized extraction gives

$$
R_{\mathbb F_2}(MM_{n\mathbin{\dot-}\lfloor\sqrt{2t}\rfloor})\le 2m,
\qquad a\mathbin{\dot-}b=\max(0,a-b).
$$

Previously the loss was $\lceil\sqrt{4t}\rceil$. For example, at $n=100$
and $t=1800$ the guaranteed side increases from 15 to 40.
The new guarantee is positive exactly when $2t<n^2$. For rank-bounded
peeling with $r\ge1$, replace $2t$ under the radical by
$2t+(r-1)t_{\ge4}$, where the second dimension counts classes modulo
degree at most three. These are finite reductions with no rank conjecture.

## What follows from a rank lower bound

Write $k=n\mathbin{\dot-}\lfloor\sqrt{2t}\rfloor$. **Assume**
$k^9\le R_{\mathbb F_2}(MM_k)^4$. Then $k^9\le(2m)^4$.
Every natural $q$ with $(2m)^4<(q+1)^9$ satisfies
$(n\mathbin{\dot-}q)^2\le2t$. The smallest such $q$ is
$\lfloor(2m)^{4/9}\rfloor$. In particular,

$$
t\ge \tfrac12\max(0,n-(2m)^{4/9})^2.
$$

With the rank assumption at every size and $m=o(n^{9/4})$, division by
$n^2$ gives $\liminf t/n^2\ge1/2$, up from the previous $1/4$ guarantee.
This uses the vanishing of $(2m/n^{9/4})^{4/9}$. Schoolbook multiplication
has zero cubic span and $n^3$ products, illustrating why size matters.

Track 19's obstruction applies to arbitrary subspaces at square codimensions.
Improving the half threshold by extraction would require additional structure
of the erasure subspaces or a different argument. The obstruction alone gives
no example of a circuit family attaining the half threshold.

[Lean module](../RhoFloor/Frontier/Track12Track19.lean) · [Audit and provenance](../BM02_REPORT.md)
