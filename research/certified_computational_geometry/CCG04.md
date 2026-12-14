# CCG-04: Exact clean-oracle fidelity and rounded radical dimension

Status: mathematical proof manuscript with exact finite certificates. Lean kernel
verification, independent proof review, and literature priority assessment remain
outstanding. This study uses generic finite binary arithmetic, not deployed
cryptographic instances.

CCG-03 settled exact communication and approximate XOR evaluation. Here we
settle the approximate clean isometry for every restricted input subspace. We
also determine the extremal common-radical dimension and the linear quotient
cost at every codimension, rather than only at lattice codimensions.

## 1. Interface and local frequency sets

Alice has an arbitrary quantum input p in a finite binary vector space P.
Bob has a label q in a finite set Q and a blank output register Z=F2^d.
The target isometry is

    |p>|q>|0> -> |p>|q>|f_q(p)>,

where each f_q:P->Z is linear. Correctness is measured on all pure inputs,
including arbitrary reference correlations. The initial shared state is
independent of the input, can be chosen subject to Schmidt number <=2^e,
and arbitrary local operations and classical communication are free.
The worst-case cap b counts logical qubits across the cut in either direction,
on every branch. Both e and b are nonnegative integers.

For the CCG matrix oracle, P=Q=V, f_q(p)=B(p,q), and
B((A,B),(C,D))=AD+CB. Write

    S_q = image of f_q^*: Z* -> P*,
    K_q = |S_q| = 2^rank(f_q),
    S = union_q S_q, K=|S|,
    L = min(K,2^(e+b)).

In the Fourier basis of the output, the local label is
ell=f_q^*(F) for a character F of Z. For fixed q, the blank output
has a uniform distribution over F. Every ell in S_q has the same
number of preimages, so its probability is 1/K_q.

## 2. Exact optimal worst-case squared fidelity

**Theorem 1 (clean fidelity LP).** Under the preceding interface, the maximum
achievable worst-case squared fidelity to the ideal clean output is

    F_clean(e,b) =
      max_{0<=x_ell<=1, sum_ell x_ell<=L}
          min_{q in Q} (sum_{ell in S_q} x_ell)/K_q
      =
      min_{pi in Delta(Q)}
          TopL( w(pi) ),

where w_ell(pi)=sum_{q:ell in S_q} pi_q/K_q and TopL is the sum of
the L largest coordinates. This includes arbitrary restricted
matrix spaces V and also any family of finite binary linear maps
in Alice's variable. The resource assumptions are essential.

### Upper bound

Choose a product input with Alice uniform on P and Bob in the pure
superposition sum_q sqrt(pi_q)|q>. Fourier-transform the ideal output.
Grouping the terms by ell gives orthogonal character states on Alice
and Bob vectors with disjoint support in the (q,F) basis. The squared
Schmidt coefficients are exactly w_ell(pi).

By the communication bound proved in CCG-01, each fully refined
actual branch, after locally discarding workspace, has Schmidt number
<=2^(e+b). A pure state of Schmidt rank at most L has squared overlap
with the ideal test state at most the sum of its L largest squared
Schmidt coefficients (project onto a left Schmidt support and use
Cauchy-Schwarz). The same bound applies to the mixture by linearity
of fidelity to a pure target. Thus every protocol has worst-case
fidelity at most TopL(w(pi)), for every pi.

### Finite minimax identity

The marginal vectors x of distributions on L-element subsets T of S
are exactly the polytope 0<=x<=1, sum x=L. Indeed a fractional
vertex would need at least two fractional coordinates, which can be
perturbed oppositely, contradicting extremality. The <=L version has
the same optimum since all coefficients are nonnegative and unused
budget can be filled. For

    a_q(T)=|S_q intersect T|/K_q,

finite minimax gives

    max_w min_q sum_T w_T a_q(T)
      = min_pi max_T sum_q pi_q a_q(T)
      = min_pi TopL(w(pi)).

Here w_T is a probability distribution over L-element subsets,
distinct from the frequency distribution w_ell(pi).

### Achievability: a weighted local instrument

Take an optimal subset distribution w_T and put

    g_q=sum_T w_T a_q(T),  g=min_q g_q.

The optimum g is positive: every S_q contains zero, so any T
containing zero gives min_q a_q(T)>0.

Bob first applies the local diagonal instrument on q with Kraus
operators indexed by T, multiplying basis q by

    sqrt(w_T a_q(T)/g_q).

Completeness follows from sum_T w_T a_q(T)=g_q. In each branch Bob
prepares the normalized projection of the blank Fourier output
onto those F for which f_q^*(F) is in T, controlled by q. For q
with a_q(T)=0 the branch amplitude is zero, so the controlled
preparation can be defined arbitrarily there.

Bob and Alice now run the exact coherent phase protocol of CCG-03
using an injective encoding of T in ceil(log2 L) bits. They can
teleport up to e of these qubits and communicate at most b further
qubits. The local phase is (-1)^ell(p); the measured copy is
erased by Hadamard measurement and classical phase correction.
All surviving labels are in T and coherence within the branch
is preserved. Bob transforms the Fourier output back.

Let the arbitrary pure input (with references) have q probabilities
rho_q. Relative to the ideal output, the unnormalized branch is
its projection onto the chosen frequencies, with a diagonal q
amplitude factor sqrt(w_T/g_q). Its inner product with the ideal is

    sqrt(w_T) sum_q rho_q a_q(T)/sqrt(g_q).

The squared fidelity of the final mixture is therefore

    sum_T w_T (sum_q rho_q a_q(T)/sqrt(g_q))^2
      >= (sum_q rho_q sqrt(g_q))^2
      >= g,

using Jensen and sum rho_q=1. This holds for every input and
reference. The upper bound and minimax identity match. QED.

This is an existence result: the classical subset outcome and
local coherent preparation can be expensive. Local gates, classical
bits, memory, and physical device time are outside this cost model.

## 3. Consequences and exact finite examples

For comparison CCG-03 proves F_XOR=L/K for the full reversible
addition oracle under the same resource budget. The clean LP gives

    1/K_max + (1-1/K_max)(L-1)/(K-1)
      <= F_clean <= min(1,L/K_max),   K>1,

where K_max=max_q K_q. The lower bound uses x_0=1 and uniform
marginal (L-1)/(K-1) on all nonzero frequencies. The upper bound
chooses a single q of maximal slice size in the Schmidt test.
When K=1 the fidelity is one.

In particular:

    F_clean(0,0)=1/K_max=2^-s(V)
    F_XOR(0,0)=1/K.

Thus the old classical maximum slice rank exactly determines the
zero-resource clean fidelity, while the full support controls
the exact communication threshold.

For a nonzero scalar-valued bilinear form, let r be the rank
of the map q->f_q in P*. Then K=2^r, and the nonzero slice supports
are all pairs {0,ell}, ell nonzero. The clean optimum is

    F_clean = (K+L-2)/(2(K-1)).

The uniform distribution over nonzero q functionals gives the
matching dual; the preceding marginal gives the matching primal.
For zero form the optimum is one. This scalar example separates
the clean and XOR fidelity frontiers even when their exact
communication costs coincide.

The exact certificate file clean04.js includes rational primal
marginals and dual distributions for five binary matrix spaces.
Each dual distribution is indexed by lexicographically sorted
distinct slice supports, which is equivalent to choosing one q
representative per support. Examples of certified values:

    space                 K      L=1        L=2       L=4       L=8
    full n=1              4      1/2        2/3       1         1
    full n=2              256    1/16       3/44      7/88      9/88
    A_00=0, n=2           128    1/16       3/32      3/20      1/4
    output-column n=2     40     1/4        7/26      4/13      5/13
    inner-index n=2       16     1/8        7/36      7/22      6/11

Entries for L>=K are interpreted as saturation at one. The
output-column and inner-index spaces are precisely CCG-02's c=1
families. At L=2 the output-column restriction gives better
clean fidelity (7/26 vs 7/36), although it needs more qubits for
exact coherent evaluation (6 vs 4). This is a finite separation
of resource optima for approximate and exact arithmetic.

Candidate marginals were discovered using SciPy/HiGHS, then
rationalized. The committed verifier has no numerical optimizer
or dependencies: it recomputes the slice supports from explicit
matrix multiplication and checks primal feasibility, dual
normalization, and equality of the lower and upper objectives
using BigInt integer arithmetic. The receipt contains 18
matching primal-dual certificates plus seven analytic endpoint
values, and 510 scalar formula checks.

## 4. Rounded common-radical theorem

Return to square matrices M=Mat_n(F2), d=n^2, W=M x M. Let V<=W
have exact codimension H, and let

    R(V)={p in V : B(p,q)=0 for all q in V},
    t(V)=dim V-dim R(V).

The trace symplectic form omega_I from CCG-02 is nondegenerate.
For the linear operators T_F(A,B)=(FA,BF) we have

    omega_I(T_F p,q)=tr(F B(p,q)).

Write U=span{T_F r : F in M,r in R(V)}. Then U<=V^perp, so
dim U<=H.

**Lemma (rounded expansion).** For any linear subspace R<=W,

    dim span_F T_F(R) >= n ceil(dim R/n).

Proof. Let E be the span of all rows of first matrices in the
projection of R onto its first component. Let J be the span
of all columns of the pure second-component subspace
{B : (0,B) in R}. Put a=dim E and c=dim J.

The first projection of span_F T_F(R) is exactly the space of
matrices with all rows in E, of dimension na. Inclusion in that
space follows from left multiplication. Conversely matrix units
isolate and move a row to any prescribed position, and sums
generate every allowed row. In the kernel of this projection,
span_F T_F(R) contains all pure second matrices with columns in
J, of dimension nc, by right multiplication and column matrix
units. Hence dim span_F T_F(R)>=n(a+c).

Projection rank-nullity on R gives dim R<=na+nc. Because a+c
is integral, the conclusion follows. QED.

**Theorem 2 (exact radical frontier).** For every n>=1 and
0<=H<=2d,

    max_{codim V=H} dim R(V)
       = min(n floor(H/n), 2d-H).

Proof. The lemma applied to R(V), together with dim U<=H,
gives dim R(V)<=n floor(H/n). The ambient dimension of V gives
the other bound.

For H<=d, write H=nk+j with 0<=j<n. Restrict the first k
columns of A to zero, leaving B arbitrary, then impose j
independent coordinate constraints on the remaining A entries
(if j>0 then k<n). All pairs with A=0 and B supported on its
first k rows are still in the common radical: the corresponding
inner-index products vanish against V. This supplies dimension
nk, meeting the bound. For H>=d, choose a subspace of M x {0}
of dimension 2d-H; its polarization is zero everywhere. QED.

In particular the minimal dimension of a sufficient fixed
linear quotient is exactly

    min_{codim V=H} t(V)
       = max(0, 2d-H-n floor(H/n)).

The same formula holds when H is an upper budget h<=2d, since
the right-hand side is nonincreasing. For any larger h it is zero.
The minimum is attained by the stated witnesses.

This is the exact cost of the restricted one-way strategy
in which Alice sends a fixed binary linear quotient of p
that is sufficient to evaluate B(p,q) for every q. Its kernel
must lie in R(V); conversely the quotient by R(V) is sufficient
and the Hadamard erasure protocol of CCG-02 preserves coherence.

It does not supply a matching lower bound for the unrestricted
two-input communication frontier: the Fourier label protocol
can send a nonlinear encoding whose length is ceil(log2 |S|),
and the support S need not fill its span of dimension t(V).
For example in CCG-02's output-column space with c=1 and n>=2,
K=2^n(1+(2^n-1)^2), hence ceil(log2 K)=3n, whereas t=n^2+n.
For n>=3 the gap is n^2-2n qubits. A bound on linear quotient
dimension alone therefore cannot settle the remaining nonlattice
communication frontier.

## 5. Reproduction and remaining work

Run in this directory with Node.js 18 or later:

    node clean04.js > regenerated_clean04.json
    cmp clean04_receipt.json regenerated_clean04.json
    node radical04.js > regenerated_radical04.json
    cmp radical04_receipt.json regenerated_radical04.json

The radical check independently computes the common-radical
kernel by exact binary rank, enumerates all 417,204 subspaces
for n=1,2 (with Gaussian count checks), and checks 832 seeded
subspace fixtures at n=3,4, including explicit module expansion
ranks. It verifies matching structured witnesses at all 64
dimension/codimension points for n=1..4. Seeded fixtures may
repeat and are not exhaustive in higher dimensions.
The mathematical proof applies at every n independently of
these finite checks.

The fixed-cap approximate clean problem is now reduced exactly
to a finite LP; its expected-communication variant remains open
here, because the optimal weighted instrument can have input-
dependent branch probabilities. The nonlattice exact unrestricted
communication minima for j>=2 remain open. The rounded expansion
lemma gives a focused Lean formalization target using projection
rank-nullity and matrix-unit actions. The clean LP theorem would
need a separate formal quantum information model.

No new tensor-rank result for BM-02, ECDLP hardness conclusion,
cryptographic attack, Shor resource reduction, hardware cost
claim, or device experiment is asserted. The full unrestricted
circuit barrier at one half remains open.
