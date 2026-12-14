# CCG-05: Full frequency support at small codimension and the regularized clean communication rate

Status: mathematical proof manuscript with exact finite checks. Lean kernel
verification, independent mathematical review, and literature priority
assessment remain outstanding.

This continuation of CCG-04 settles all codimensions below the first
positive lattice point, extends the support theorem to rectangular inner
products and subspaces near a classified lattice extremizer, and derives
the asymptotic clean-oracle communication rate for arbitrary finite
linear families. It also solves the scalar-valued clean family at every
block length and finite expected-communication budget.

The oracle and cost contracts are those of CCG-03/04. Local computation
and classical communication are free. Input registers, including their
reference correlations, must be preserved; squared fidelity is measured
against the required pure output. Initial shared resources may be chosen
independently of the input with Schmidt number <=2^e, and b counts
logical qubits crossing a fixed bipartite cut in either direction.
Integers e,b are nonnegative. All arithmetic instances are generic.

## 1. A full-support theorem for small codimension

Let X=F2^n and Y=F2^c, n>=1, 1<=c<=n. Put

    W_c = Hom(Y,X) x Hom(X,Y),
    B((A,B),(C,D)) = AD+CB,
    V <= W_c, codim(V)=j,
    S(V) = { tr(F B(-,q))|V : F in Mat_n(F2), q in V }.

**Theorem 1.** If j<n, then

    S(V)=V*,    |S(V)|=2^(2nc-j).

Proof. Every functional on V extends to W_c. By the nondegenerate
rectangular trace pairings, an extension has the form

    ell(A,B)=tr(A X0)+tr(Y0 B),

with X0 an c-by-n matrix and Y0 an n-by-c matrix. Here both products
in the traces are n-by-n.

Choose an F2-linear identification of F_(2^n) with F2^n and let G_a
be the n-by-n matrix of multiplication by field element a.
The map a->G_a is linear, and G_a is invertible for every a!=0.
The map

    a -> (G_a Y0, X0 G_a)

is linear from an n-dimensional binary space into W_c. Its composition
with the quotient W_c/V has rank at most j<n. Its kernel therefore
contains a nonzero a. For this a put G=G_a, F=G^(-1) and
q=(C,D)=(G Y0,X0 G), which belongs to V.

Cyclicity of trace gives, for every p=(A,B),

    tr(F(AD+CB))
      = tr(F A X0 G)+tr(F G Y0 B)
      = tr(A X0)+tr(Y0 B)
      = ell(p).

Thus the desired extension, restricted to V, is a frequency in S(V).
The reverse inclusion is by definition. QED.

This uses the invertible multiplication subspace of a finite field,
a special case of the rank-metric constructions used in CCG-02.
It requires no tensor-rank conjecture.

### Corollary 1: exact first interval of the square frontier

For the square model W=Mat_n(F2)^2 and every 0<=h<n,

    C_*(n,h)=2n^2-h.

Indeed every V of exact codimension H<=h has full support and
CCG-03 gives exact unassisted cost 2n^2-H for either the clean or XOR
interface. Subspaces of codimension h exist, attaining the minimum.
For a chosen entanglement budget e, the minimum is
max(0,2n^2-h-e). This settles every h below the first positive lattice
point, not only h=0 and h=1.

The theorem also implies that the common radical of any V at these
codimensions is zero, recovering this case of CCG-04 by a stronger
support statement.

### Corollary 2: exact cost inside a lattice extremizer

Take a square-space lattice extremizer V0 of codimension nk,
0<=k<n, classified in CCG-03. In its notation, A annihilates an
inner column subspace J and B has image in the annihilator of an
inner row subspace E, with E annihilating J and dim E+dim J=k.
The quotient of ker(E) by J has dimension c=n-k. Restricting A to
ker(E)/J and projecting B into it gives a surjective linear map

    pi:V0 -> W_c,

whose kernel is the common radical R0, of dimension nk. To see
surjectivity, extend arbitrary linear maps on the active quotient
to the indicated constrained ambient maps by choosing complements
and linear sections. The polarized output depends only on pi(p)
and pi(q).

Now take V<=V0 of exact square-space codimension H=nk+j with
0<=j<n. Set U=pi(V). Rank-nullity gives

    codim_{W_c} U = j-(nk-dim(V intersect R0)) <= j.

Theorem 1 applied to U shows that S(U)=U*. Each q in U has a lift
in V, and the restricted output factors through pi in both inputs.
Consequently S(V)=pi^*(U*) and

    ceil(log2 |S(V)|)=dim U
                    =2n(n-k)-j+(nk-dim(V intersect R0)).

Thus the exact minimum within this class of subspaces is
2n(n-k)-j. It is attained by retaining R0 and imposing j independent
constraints on active coordinates. This proves full support on the
effective quotient of all such witnesses, rather than merely an
upper bound from a linear quotient protocol.

For arbitrary V with H>=n and H mod n>=2, it is still open in this
work whether a minimizer can always be found inside a lattice
extremizer. Corollary 2 does not assume or prove that containment.
The general nonlattice bounds of CCG-03 therefore remain in force
outside the solved interval and class.

## 2. Regularization of clean fidelity

We now use the general linear family of CCG-04. Alice's label space
is a finite binary vector space P, Bob has a finite nonempty set Q,
and f_q:P->Z is linear for each q, where Z is a finite binary vector
space. Put

    S_q = im(f_q^*), K_q=|S_q|, S=union_q S_q, K=|S|,
    u_q(ell)=1/K_q if ell in S_q, 0 otherwise,
    W = conv{u_q : q in Q}.

All probability distributions below are on S. All logarithms in
entropy and rates are base two. Define

    H_* = max_{w in W} H(w).

For N independent uses of the oracle interface, the task maps
(p_1,...,p_N),(q_1,...,q_N) to the tuple of clean outputs. Inputs
may be entangled across the N slots or with arbitrary references.
For each fixed q sequence the map is still linear in Alice's
entire input, so CCG-04's exact finite LP applies on S^N.
The slice distribution for q=(q_1,...,q_N) is the product
u_{q_1} x ... x u_{q_N}.

We first record an entropy identity used in both resource bounds.

**Lemma 2 (entropy center).** If K>1, a maximizer w_* exists and
has positive mass at every ell in S. For every q,

    C(u_q,w_*) = sum_ell u_q(ell) log2(1/w_*(ell)) <= H_*.

Consequently

    H_* = min_v max_q C(u_q,v),

where v ranges over all distributions on S and cross-entropy is
infinite if it assigns zero mass to a positive u_q coordinate.

Proof. The finite convex hull is compact and entropy is continuous.
It contains a strictly positive point (average over all q).
If a maximizer has a zero coordinate, mixing it slightly with this
positive point produces a positive -t log t contribution which
dominates the O(t) changes on nonzero coordinates, contradicting
maximality. Directional differentiation from w_* toward u_q gives
C(u_q,w_*)-H_*<=0. Conversely for any v, write
w_*=sum_q pi_q^* u_q. Then

    max_q C(u_q,v) >= C(w_*,v) = H_*+D(w_*||v) >= H_*.

Nonnegativity of relative entropy gives the last inequality. QED.

The case K=1 is local and all resource rates below are zero.
In the remaining proofs set M=max_ell log2(1/w_*(ell)), which is
finite and positive for K>1.

### Theorem 3: exact asymptotic threshold and strong converse

Let F_N(e,b) denote the optimum worst-case squared fidelity of the
N-use clean isometry under a fixed worst-case communication cap.
For any delta>0:

* If e+b >= ceil(N(H_*+delta)), then

      F_N(e,b) >= 1-exp(-2 N delta^2/M^2).

* If e+b <= N(H_*-2 delta), then

      F_N(e,b) <= exp(-2 N delta^2/M^2)+2^(-N delta).

Proof of achievability. For a frequency sequence ell^N define
I(ell^N)=sum_i log2(1/w_*(ell_i)). Use the set

    T={ell^N : I(ell^N)<=N(H_*+delta)}.

Every element has w_*^N probability at least 2^(-N(H_*+delta)).
Their probabilities sum to at most one, hence
|T|<=2^(N(H_*+delta)). Its indicator is feasible in the CCG-04
primal LP with the stated budget. On any fixed q sequence, the
random variables log2(1/w_*(ell_i)) are independent, bounded in
[0,M] and have mean sum <=NH_* by Lemma 2. Hoeffding's inequality
bounds the probability of T's complement by exp(-2N delta^2/M^2).
This holds uniformly over q sequences. The primal LP theorem
turns this support coverage into the stated worst-case fidelity
guarantee for arbitrary quantum inputs, including reference
correlations.

Proof of converse. Choose pi^* whose mixture is w_* and the
product distribution (pi^*)^N for the CCG-04 product-input Schmidt
test. Its squared Schmidt coefficients are w_*^N. The upper
bound is the sum of the largest min(K^N,2^(e+b)) coefficients.
The total mass with I<N(H_*-delta) is <=exp(-2N delta^2/M^2)
by the lower-tail Hoeffding bound for iid draws from w_*.
Every other coefficient is at most 2^(-N(H_*-delta)).
A set of at most 2^(e+b) such coefficients therefore contributes
at most 2^(-N delta) under the claimed budget. QED.

In particular the optimal asymptotic resource rate in e+b is H_*:
a rate strictly above it allows fidelity tending to one, and a
rate strictly below it forces fidelity tending to zero. A
sublinear overhead, for example using delta=N^(-1/3), suffices
for the vanishing-error achievability at rate H_*.

The exactly coherent cost of N uses is ceil(N log2 K) before
subtracting e, because the support is S^N. The approximate XOR
oracle has threshold log2 K as well by CCG-03's exact formula.

### Strict clean-versus-XOR rate separation

Let K_max=max_q K_q. For K_max<K we have

    log2 K_max < H_* < log2 K.

The first strict inequality follows by taking a uniform maximum
slice and mixing in a slice that supplies a new frequency. Entropy
increases for a sufficiently small positive mixing parameter
by the same zero-coordinate argument as Lemma 2. For the other
inequality, every S_q is a linear subspace and contains zero.
Thus every w in W satisfies w(0)>=1/K_max>1/K; no such w is
the uniform distribution on S. Compactness and the unique
maximum-entropy distribution on S give the strict gap.
If K_max=K, that maximum slice is all of S, so H_*=log2 K.
These facts fully characterize when the regularized clean rate
is strictly smaller than the XOR rate.

The following optional upper bound uses only K and K_max:

    H_* <= H_2(a)+(1-a)log2(K-1), a=1/K_max, K>1.

At fixed mass p at zero, entropy is maximized by equal remaining
masses, giving H_2(p)+(1-p)log2(K-1). This is decreasing for
p>=1/K, so apply p>=a. H_2 is the binary entropy.

## 3. Expected communication in the regularized problem

Allow a variable number B_N of transmitted qubits on each branch.
Fix chosen initial entanglement budgets e_N with e_N/N -> E>=0.
Let mu_N be a worst-case bound on E[B_N] over all pure inputs,
including references, and f in [0,1] be a required asymptotic
worst-case fidelity (liminf of achieved fidelities at least f).

**Theorem 4.** The infimum of achievable limsup mu_N/N over
protocol sequences satisfying these requirements is

    f * max(0,H_*-E).

Proof of lower bound. For E>=H_* or f=0 this is immediate.
Otherwise choose delta>0 with H_*-2delta>E. Use the same
product-input test as in Theorem 3. In a fully refined branch
of actual communicated cost j, the Schmidt-number bound is
2^(e_N+j), even if the choice of j depends on earlier measurement
outcomes. Conditional fidelity with the pure ideal test output
is bounded by its corresponding top coefficients.
Every branch with e_N+j<=N(H_*-2delta) has conditional fidelity
at most eta_N=exp(-2N delta^2/M^2)+2^(-N delta); higher-cost
branches have fidelity at most one. If the test fidelity is F,
the higher-cost branches must have total probability at least
F-eta_N. Each such branch has cost greater than
N(H_*-2delta)-e_N. For sufficiently large N this threshold is
positive, and thus

    mu_N >= (N(H_*-2delta)-e_N) * max(0,F-eta_N).

This is a lower bound on the actual expectation on one allowed
test input, hence on the worst-case expectation. Divide by N,
use F>= the worst-case fidelity, and let delta tend to zero.

Proof of upper bound. Use an independent shared classical coin
to choose, with probability f, a near-perfect fixed-cap protocol
from Theorem 3 with delta_N=N^(-1/3) and
b_N=max(0,ceil(N(H_*+delta_N))-e_N). With the remaining
probability choose any zero-communication channel. On every
input, fidelity to its ideal pure output is linear in the
resulting mixture and at least f(1-o(1)); expected communication
is at most f b_N. Taking the limit gives the matching bound.
QED.

For f=1 this solves the vanishing-error expected-cost rate.
For f<1 it is a different resource contract from requiring
every branch to be accurate. The optimal asymptotic solution
can deliberately randomize whether to spend the high budget.
No conditional-on-success, heralded-correctness, latency, or
qubit-time conclusion follows from this theorem.

## 4. Exact scalar-valued block frontier

Suppose the output is scalar and the nonzero linear functionals
f_q run through every nonzero element of an r-dimensional
binary subspace, r>=1 (as for a scalar bilinear map with the
second variable in a vector space). Here K=2^r; every nonzero
slice is {0,ell}, and a zero slice, if present, is {0}.
The entropy center is

    w_*(0)=1/2,
    w_*(ell)=1/(2(K-1)) for ell!=0,
    H_*=1+(1/2)log2(K-1).

Indeed symmetrizing over permutations of the nonzero labels
does not decrease entropy, and the admissible zero mass is
at least 1/2. The displayed distribution is attained by
uniformly mixing the nonzero slices and maximizes entropy
under that constraint.

**Theorem 5.** For N uses and L=min(K^N,2^(e+b)), the exact
fixed-cap clean fidelity is TopL(w_*^N).

Proof. The product of the uniform distributions on the nonzero
q functionals is a dual witness in CCG-04, giving this upper
bound. The coefficient of a frequency word with j nonzero
letters is 2^(-N)(K-1)^(-j). The top-L marginal selects all
words in low-weight shells first, with a constant fractional
marginal across the last partially selected shell. This is
a feasible primal marginal, nonincreasing in j. For a q sequence
with t nonzero entries, the number of nonzero letters in its
uniform slice distribution is Binomial(t,1/2). A coupling by
adding independent Bernoulli trials shows that the expectation
of this nonincreasing marginal is minimized at t=N. There it
equals the dual value TopL(w_*^N). QED.

For an explicit finite formula set

    D_j=binomial(N,j)(K-1)^j,
    A_j=sum_{i<j} D_i.

Choose the least j with A_j+D_j>=L. Then

    F_N(e,b)=2^(-N) [
       sum_{i<j} binomial(N,i) + (L-A_j)/(K-1)^j
    ].

This includes L=K^N. It reduces to the single-use result of
CCG-04 and entails no approximation in the finite block formula.

The same product dual works for every communication cap.
Hence for the scalar family at each N, an additional finite
expected-communication cap mu and worst-case branch cap Bmax
give exactly the upper concave envelope of the points

    (j,F_N(e,j)), j=0,...,Bmax,

with cost at most mu. For the upper bound apply the branchwise
Schmidt-number test at actual branch cost and average; this
uses the same test distribution at every j. For the lower bound
choose a budget by shared classical randomness and run its
exact fixed-cap protocol. Two budget points suffice by finite
linear programming.

For arbitrary non-scalar families the same reasoning gives
the following finite bounds: the upper concave envelope of
the fixed-cap optima is achievable; an upper bound is the
minimum, over pi on Q^N, of the upper concave envelope of the
Schmidt-test top-L values for w(pi). When a single pi is optimal
at all relevant caps these bounds coincide. Without that
condition the two optimizations need not commute; we do not
assert a general finite expected-cost formula. Theorem 4
settles the asymptotic expected-cost problem regardless.

### Finite block examples

The table gives exact minimum integer unassisted communication
at N=128, using the closed formula and rational fidelity
comparisons. H_* is displayed numerically.

    rank r   H_* per use     90%     99%     exact
      1      1.000000        128     128       128
      2      1.792481        237     244       256
      4      2.953445        401     421       512
      8      4.997177        691     736      1024

These are logical-qubit communication budgets for generic
scalar linear families, not gate counts or hardware forecasts.
For r=8 the 99% finite-block budget is 736 versus the exact
1024. As N grows the vanishing-error clean rate approaches
1+(1/2)log2(255), while the exact rate remains 8.

## 5. Verification and next steps

From this directory with Node.js 18+:

    node frontier05.js > regenerated05.json
    cmp frontier05_receipt.json regenerated05.json

The script constructs multiplication matrices of binary extension
fields for n=1..4 and verifies their inverses. It checks the
invertible witness on 78,596 trace-dual representatives, of which
65,796 are exhaustive at n<=2 and 12,800 are seeded at n=3,4.
The tests span every active c=1..n and codimension j<n. Each witness
is checked against the actual constraints and against the trace
functional on every ambient generator. Seeded cases may repeat;
they are not a full enumeration of the larger spaces.

The scalar block verifier compares the exact BigInt formula to
direct sorted coefficient lists in 218 cases and checks 798
primal shell inequalities/equalities. It computes 64 minimum-budget
points for r=1,2,4,8 and N=1,2,4,8,16,32,64,128 at target fidelities
90% and 99%, checking the attained threshold and failure of the
previous integer budget. Only displayed entropy/rate estimates
use floating-point values; the finite fidelity tests use exact
integer arithmetic.

The algebraic and information-theoretic proofs above are independent
of the finite checks. The general entropy identity uses ordinary
finite-dimensional convex analysis, Hoeffding's inequality and
the already stated CCG-04 resource theorem. The code does not
simulate a quantum device or certify the quantum proofs in Lean.

A focused Lean target is Theorem 1: given an n-dimensional
linear family of invertible multiplication maps (except at zero),
prove the quotient kernel nonzero via rank-nullity, then transport
the two rectangular trace pairings. Construction of the finite
field family can be a separate lemma. The CCG-04 radical theorem
can be formalized in the same generic matrix layer, independently
of any quantum semantics. The entropy and expected-cost theorems
would require a separate formal quantum information interface.

Remaining: unrestricted nonlattice codimensions beyond those solved
or classified here, finite expected-cost clean fidelity in general,
local gate/classical message complexity of the optimal protocols,
Lean verification and independent review. No new tensor-rank
lower bound for BM-02, deployed cryptographic hardness statement,
Shor resource reduction, or physical hardware scaling claim follows
without further model-preserving reductions.
