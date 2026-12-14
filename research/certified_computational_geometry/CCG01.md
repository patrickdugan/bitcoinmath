# CCG-01: Coherent slice rank of restricted polarized multiplication

Status: **mathematical proof manuscript + exact finite checks**. No Lean
kernel check or independent human proof review has been performed.

This is the first experiment in Certified Computational Geometry. It links
the upstream polarized matrix multiplication extraction theorem to a
communication cut for coherent evaluation, with a fixed quantum interface.
The study uses generic binary matrices only.

Source baseline: bitcoinmath commit
`e66a17a019afe5dfe59047da033f276005e73301`,
`rhofloor/RhoFloor/Frontier/Track19.lean`, theorem
`polarized_sharp_square_extraction` (around line 1835).
The quantum interface follows the resource-accounting direction of
patrickdugan/hybrid-notebook, particularly
`paper/coherent_width/FIBER_SEPARATORS.md` at commit
`17f948db141c075f3ef97d97374d5b2af10b4128`.
These sources are separate proof models; the bridge below is new to this
manuscript and its literature priority has not been audited.

## 1. Algebraic cut invariant

Let W = Mat_n(F2) x Mat_n(F2), V <= W, and define

    B((A,B),(C,D)) = AD + CB.
    L_q : V -> Mat_n(F2), p |-> B(p,q)
    s(V) = max_{q in V} rank_F2 L_q
    s_*(n,h) = min_{codim V <= h} s(V).

Here the letter B in a pair denotes a matrix; B(p,q) is the polarized
bilinear map. All ranks are ordinary linear ranks, distinct from the
tensor rank of the full bilinear map.

### Proposition 1: transfer from Track 19

For c = max(0, n - floor(sqrt(h))),

    s_*(n,h) >= c^2.

Proof. Apply polarized_sharp_square_extraction to V. Taking Y=0 and
X=0 gives i(X)=(PhiA X,0) and j(Y)=(Lambda(PhiB Y),PhiB Y) in V,
respectively. Its exact product identity yields

    P B(i(X),j(Y)) Q = XY.

Fix Y=I_c and q=j(I_c). The linear composition X -> i(X) ->
L_q(i(X)) -> P L_q(i(X)) Q is the identity on Mat_c(F2).
Its rank is c^2, hence rank L_q >= c^2. For c=0 the statement is
trivial. This proof uses the actual extraction interface, not a claimed
identification of circuit or quantum complexity measures. QED.

### Proposition 2: exact codimension-one frontier

For every n >= 2,

    s_*(n,0) = s_*(n,1) = n^2.

Proof. For the full space, q=(0,I_n) works. Any hyperplane V is
defined by tr(FA)+tr(GB)=0 for matrices F,G not both zero, since the
trace pairing is nondegenerate. If F=0, exchange the roles of the
two matrices and transpose them: (A,B) -> (B^T,A^T). This is a
linear isomorphism carrying the polarized output to its transpose.
It exchanges the two dual coefficients up to transpose, preserves
slice rank, and allows the assumption F != 0.

Choose q=(U,I_n) with tr(FU)=tr(G) and FU != G. The trace equation
defines an affine hyperplane of size 2^(n^2-1). The map U -> FU
has rank n rank(F) >= n >= 2 (it acts on each column independently),
so the solution set FU=G is empty or has size <=2^(n^2-2).
There is therefore a valid U outside that solution set.

On W the slice L_q(A,B)=A+UB is onto and has kernel
{(UB,B): B arbitrary}. Restricting the defining hyperplane equation
to this kernel gives tr((FU+G)B)=0, a nonzero linear constraint.
Thus dim(ker L_q intersect V)=n^2-1 and rank(L_q|V)=n^2.
This equals the dimension of the output, proving sharpness. QED.

For n=1 the hypothesis n>=2 matters: every one-dimensional
subspace is isotropic for the alternating scalar form, so
s_*(1,1)=0.

### Proposition 3: a strengthened nonvanishing frontier

For n>=2 and h<n^2,

    s_*(n,h) >= 2.

Proof. Suppose every slice has rank at most one. If two nonzero
slices L_a and L_b have distinct image lines, their nonzero linear
coordinate functionals f,g admit a common point y with f(y)=g(y)=1
over F2 (either they agree or their joint map is onto).
Then L_y(a) and L_y(b) are independent, because the polarized
map is symmetric. This contradicts rank L_y<=1. Thus the span of
all polarized outputs has dimension <=1.

There exists an invertible matrix F annihilating that output span
under the trace pairing. If the span is zero, use the identity.
Otherwise let M be its nonzero generator and choose invertible
S,T such that SMT=diag(I_r,0). A permutation matrix P for an
n-cycle has zero diagonal for n>=2, so F=TPS is invertible and
tr(FM)=tr(P SMT)=0.

The scalar alternating bilinear form omega_F((A,B),(C,D))
=tr(F(AD+CB)) is nondegenerate on W: test separately against
(0,D) and (C,0), and use invertibility of F and nondegeneracy of
the trace pairing. Since all polarized outputs on V are annihilated,
V is isotropic for omega_F. Nondegeneracy gives
dim V <= dim W/2=n^2, contradicting h<n^2. QED.

### Corollary: exact n=2 frontier

For h=0,...,8, s_*(2,h) = 4,4,2,2,0,0,0,0,0.

The lower bounds follow from Propositions 2 and 3. At h=2,
take all A and all B with second column zero. Every polarized
output has second column zero, so s(V)<=2; this same subspace
is allowed at h=3. At h>=4 take B=0, so the polarization is zero.
These are matching witnesses. The exhaustive program independently
enumerates every subspace, including non-product subspaces.

## 2. Quantum interface and resource theorem

Fix a public q in V. The desired clean coherent evaluation on a
bipartite cut is the isometry

    |p>_A |0>_B -> |p>_A |L_q(p)>_B

for every computational basis label p in V, extended linearly to
superpositions. Here A and B in subscripts are laboratories.
The input is initially local to Alice. The output register is
at Bob, Alice's input register is preserved, and other ideal
registers may be locally discarded. Initial shared resources
have Schmidt number <=2^e (e=0 includes arbitrary separable
states); a quantum communication budget b counts every qubit
crossing the cut in either direction in each branch. Local
ancillas, arbitrary local instruments, adaptive classical
communication, and measurements are allowed. No uncounted
quantum communication or entanglement source is allowed.

Let r=rank L_q. Select a complement to ker L_q in V and give
Alice the uniform coherent superposition over its 2^r labels.
The ideal output on the two laboratories is a maximally entangled
state of Schmidt rank D=2^r. Its local labels may be decoded
reversibly; no assumption about full matrix multiplication
circuit synthesis is needed.

### Theorem 4: coherent slice communication bound

If the actual reduced output has squared fidelity F with this
pure ideal test state, then

    F <= min(1, 2^(e+b-r)).
    e+b >= r + log2(F), if F>0.

Proof. Refine any local instruments and any initial mixed-state
ensemble into pure branches. Local Kraus operations cannot
increase Schmidt rank. Sending a qubit across the cut increases
the rank by at most two: expand each Schmidt vector on the
sending side in the two-dimensional transmitted basis and
regroup. Repeating for at most b qubits gives rank <=2^(e+b)
in every branch. Locally tracing out registers preserves the
corresponding Schmidt-number upper bound (expand in local
orthonormal bases).

A normalized bipartite pure state of Schmidt rank <=K has
squared overlap at most min(1,K/D) with a maximally entangled
state of rank D. In its coefficient matrix the sum of at most
K singular values is bounded by sqrt(K) times the Frobenius
norm; restricting to the ideal local subspaces can only reduce
that norm. Equivalently, project onto its left Schmidt support
and use Cauchy-Schwarz. Fidelity to the pure target is linear
in the actual density matrix, so the bound also holds for the
branch mixture. QED.

Consequences: exact evaluation requires e+b>=r. A guarantee of
trace distance <=epsilon on the test input implies
F>=1-epsilon, giving e+b>=r+log2(1-epsilon). Choosing the
hardest public slice yields the lower bound for a uniform
oracle family, with r=s(V). Proposition 1 then yields the
Track19-based floor; Propositions 2 and 3 strengthen it.

For e=0 and exact evaluation of a single public fixed slice,
b=r is achievable: Alice coherently computes r coordinates
of the image into a fresh register, sends those qubits, and
Bob locally decodes the image. Alice's original label remains
unchanged. This proves the exact unassisted cut cost for this
interface. It does not establish an upper bound for a general
oracle with unknown quantum inputs on both sides.

If the interface is weakened to correctness only on basis
labels, Alice can measure the input, communicate its r output
coordinates classically, and Bob can prepare the output.
This uses e=b=0; on the uniform coherent test the resulting
dephased mixture has fidelity 1/2^r. Thus the coherence
requirement is essential.

### Qubit-time and hardware accounting

A separate timing contract is required for a memory-time
conclusion. Write b_j for the actual number of qubits sent in
branch j, as distinct from the worst-case budget b. If each
transmitted qubit is counted in live coherent storage for at
least L time units, and these contributions are separately
charged, then V_Q(j) >= L b_j. For exact evaluation the reduced
test output in every positive-weight refined branch is the
same pure ideal state, so the Schmidt-rank argument gives
e+b_j>=r for every such branch. With e=0 this implies
V_Q(j)>=L r and also E[V_Q]>=L r. The approximate, variable-
branch-budget setting requires a separate analysis. Initial
entanglement, link time, classical latency, local gates,
fault-tolerance overhead, and energy are otherwise distinct
resources and must be priced explicitly.

This is a communication-cut theorem for coherent evaluation of
generic binary matrices. It says nothing by itself about Shor
circuits, cryptanalytic runtime, deployed keys, arbitrary
simulation algorithms, or the total active width of a single
quantum processor. No such reduction is claimed.

## 3. Finite evidence

Run from this directory:

    node frontier.js > regenerated.json
    cmp frontier_receipt.json regenerated.json

Node.js 18+; no dependencies. RREF bases are enumerated exactly,
and subspace counts are checked against independent Gaussian
binomial recurrences. Each extremal witness is rechecked via
explicit image sets rather than rank elimination. The study
enumerates 5 subspaces for n=1 and 417,199 for n=2.
For n=2 the exact minimum ranks at codimension 0,...,8 are
4,4,2,2,0,0,0,0,0. Complete distributions and maximizing slice
witnesses are in the receipt. This is finite evidence plus
the separate mathematical arguments above; it is not Lean.

## 4. Next mathematical targets

- Formalize Propositions 1-3 and the exact n=2 frontier in Lean,
  preserving Track19's original theorem and using its actual types.
- Determine s_*(n,h) for n>=3, including the gap between the
  square-extraction floor and stronger cut-specific invariants.
  The coordinate-column restriction gives s_*(n,n*k) <= n(n-k).
- Extend the coherent cut theorem to genuinely unknown inputs
  at both laboratories, and explore amortized entanglement and
  variable branch budgets with explicit contracts.
- Find precise resource-preserving reductions between the
  classical circuit and quantum cut models before applying
  any conclusion to cryptographic or hardware systems.

No Lean proof code, compiler result, or GPU/QPU job is claimed.
