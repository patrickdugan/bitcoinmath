# CCG-06: Exact reliability and strong-converse exponents for repeated clean coherent evaluation

Status: mathematical proof manuscript with exact finite type-count checks.
Lean kernel verification, independent proof review and literature priority
assessment remain outstanding.

CCG-04 reduces fixed-cap clean fidelity to a finite minimax LP. CCG-05
identifies its first-order entropy threshold. Here we determine the two
exponential rates on either side of that threshold for every finite
linear family. In particular, the exponent depends on a family of
maximum Renyi entropies, rather than only on the Shannon entropy center.
We also give an exact finite reduction from frequency words to types
and a universal polynomial-factor sandwich for the optimal fidelity.

These results use the same clean-isometry interface as CCG-04.
Alice's input ranges over a binary vector space P, Bob's label q over
a finite set Q, and f_q:P->Z is linear. Both inputs are preserved,
including correlations with external reference systems. The ideal output
is f_q(p) in Bob's initially blank register. Local computation and
classical communication are free. An independently chosen initial shared
state has Schmidt number at most 2^e, and b counts all communicated
logical qubits across the bipartite cut on every branch.

The repeated task consists of N uses with arbitrary joint quantum inputs.
All logarithms below are base two unless explicitly stated otherwise.

## 1. Exact finite type reduction

Retain the frequency notation of CCG-04/05:

    S_q = im(f_q^*), K_q=|S_q|, S=union_q S_q, K=|S|,
    u_q(s) = 1/K_q for s in S_q, zero elsewhere,
    W = conv{u_q:q in Q}, m=|Q|.

Assume K>=2; the K=1 task is local. Allow any integer marginal capacity
1<=L<=K^N in the CCG-04 primal LP. The physical resource model uses
L=min(K^N,2^(e+b)). For fixed q^N, the distribution of frequencies
is the product of u_(q_i). The exact LP on S^N is

    F_N(L) = max_{0<=x<=1, sum_{s^N} x(s^N)<=L}
                 min_{q^N} E_[prod_i u_(q_i)] x(s^N).

For a frequency type P, let M_P be the number of words of that type;
T_N is the number of such types, binomial(N+K-1,K-1).
Let tau be an input-label type, and A(tau,P) be the probability of
frequency type P under any word q^N of type tau.

**Theorem 1 (exact type LP).**

    F_N(L) = max_{0<=x_P<=1, sum_P M_P x_P<=L}
                 min_tau sum_P A(tau,P) x_P.

Proof. Permuting all N slots preserves both the feasible set and the
objective of the full LP. Given any feasible marginal, average it over
all permutations. Every resulting score for a label word is an average
of old scores for permuted label words, hence is at least the old
worst-case score. The new marginal is constant on each frequency type.
The product distributions of label words of the same input type give
the same probability of each frequency type, proving the formula.
Conversely every feasible type marginal lifts to the full LP. QED.

For each tau, A(tau,P) can be computed without listing frequency words:
it is the coefficient of the monomial with exponents NP in

    prod_q (sum_{s in S_q} X_s / K_q)^(N tau_q).

With fixed alphabets the number of type variables and input-type
constraints is polynomial in N, though the exponents depend on the
alphabet sizes. This is a reduction of the classical LP, not a claim
that the optimal coherent instrument has polynomial gate cost.

**Corollary 2 (universal finite sandwich).** Define

    x_low(P)=min(1,L/(T_N M_P)),
    x_up(P)=min(1,L/M_P),
    B_low=min_tau sum_P A(tau,P) x_low(P),
    B_up =min_tau sum_P A(tau,P) x_up(P).

Then

    B_up/T_N <= B_low <= F_N(L) <= B_up.

Indeed each type contributes at most L/T_N to the cost of x_low,
which is feasible. Any feasible marginal has x_P<=x_up(P).
Pointwise x_low>=x_up/T_N. The CCG-04 achievability theorem gives
a coherent protocol for the balanced type marginal. It follows that
this single explicit marginal loses at most log2(T_N) in the
negative logarithm of fidelity, at any N and any capacity L.

A second feasible marginal includes every full type class with
T_N M_P<=L and excludes the others. Its minimum coverage is an
alternative lower bound, useful for the error exponent. Neither
of these simple marginals must attain the exact finite LP optimum.

## 2. Exact asymptotic variational formulas

For a joint distribution J(q,s) supported on the allowed pairs
s in S_q, write tau=J_Q, P_J=J_S, and nu_q=J(s|q). Define

    D_c(J) = sum_q tau_q D(nu_q || u_q)
           = D(J || tau_q u_q(s)).

Terms with tau_q=0 are zero. D_c is continuous on the compact
allowed joint simplex: it is the conditional cross-entropy minus
conditional entropy, and u_q is strictly positive on its support.

Let L_N be integer capacities with 1<=L_N<=K^N and
R_N=(log2 L_N)/N -> R, where 0<=R<log2 K.
For the physical model take the corresponding integer e+b rate.
The strict upper endpoint ensures F_N(L_N)<1 for large N:
every frequency word occurs in some slice, so unit fidelity
requires every marginal to be one. Fidelity is always positive.

**Theorem 3 (strong-converse exponent).**

    E_sc(R) := lim_N -(1/N) log2 F_N(L_N)
      = max_tau min_{J:J_Q=tau}
           [D_c(J)+(H(P_J)-R)_+].

**Theorem 4 (reliability exponent).**

    E_err(R) := lim_N -(1/N) log2(1-F_N(L_N))
      = min_{J:H(P_J)>=R} D_c(J)
      = min_{P:H(P)>=R, w in W} D(P||w).

These formulas hold for every convergent capacity-rate sequence
in the specified interval, including R=0 and the Shannon threshold.
At the exact full capacity L_N=K^N fidelity is identically one.
No general boundary limit at rate log2 K is asserted for arbitrary
sub-full sequences.

### Type estimates

For any empirical joint type J of denominator N with label
marginal tau, the probability of that conditional type under a
fixed q^N of type tau lies between

    (N+1)^(-mK) 2^(-N D_c(J))  and  2^(-N D_c(J)).

For a frequency type P,

    (N+1)^(-K) 2^(N H(P)) <= M_P <= 2^(N H(P)).

For completeness these are elementary multinomial estimates.
A multinomial type of length a has size at most 2^(a H)
because its probability under its own empirical distribution
is at most one. That empirical type has maximal probability:
the ratio for any other count vector to it is a product of
factors <=1, by comparing factorials against the empirical
counts. Coordinates of empirical mass zero are omitted. Since
there are at most (a+1)^K types, its probability is at least
(a+1)^(-K). This proves the lower size bound. Applying the
size estimates to each input-label row of a conditional type
and multiplying by its probability per word proves the first
display. There are at most (N+1)^(mK) joint types and at most
(N+1)^K frequency types.

### Proof of Theorem 3

For fixed empirical tau put

    g_N(tau) = min_{joint types J:J_Q=tau}
                   [D_c(J)+(H(P_J)-R_N)_+].

For any feasible symmetric marginal,
x_P<=min(1,L_N/M_P)<=(N+1)^K 2^(-N(H(P)-R_N)_+).
Summing conditional-type probabilities therefore gives an upper
bound of (N+1)^(mK+K) 2^(-N g_N(tau)) on that input's fidelity
score. Choose an empirical tau maximizing g_N.

For the feasible x_low of Corollary 2, use
x_low(P)>=(N+1)^(-K) 2^(-N(H(P)-R_N)_+).
For every tau the single minimizing conditional type supplies a
score at least (N+1)^(-mK-K) 2^(-N g_N(tau)).
Taking the worst tau proves the matching lower bound with the
same polynomial factor. Consequently

    |-(log2 F_N)/N - max_tau g_N(tau)|
       <= (mK+K) log2(N+1)/N.

The empirical max-min converges to the stated continuous one.
To justify this without interchanging limits informally, parameterize
J by tau and a conditional distribution in the fixed product of
simplices on S_q. The objective is continuous on their compact
product and therefore uniformly continuous. Every tau is approximated
by empirical tau; for fixed empirical tau, rounding each conditional
row to integer counts of its row length gives a joint approximation
with total variation O(mK/N), even for very short rows. This gives
uniform convergence of the inner minima over empirical tau to their
continuous counterparts. The latter minimum is continuous in tau
by uniform continuity on the fixed compact conditional domain.
Taking the maximum over the increasingly fine input types and
using R_N->R proves the limit. QED.

### Proof of Theorem 4

Choose all frequency types with
H(P)<=R_N-(log2 T_N)/N. Their combined size is at most L_N,
so their indicator is a feasible marginal. For any tau its error
score is bounded by the sum of conditional-type probabilities
outside this set. The worst such sum is at most (N+1)^(mK)
times 2^(-N a_N), where a_N is the minimum D_c(J) over joint
types with output entropy above that threshold. If the set is
empty the error bound is zero. Compactness and continuity give
liminf a_N >= min_{J:H(P_J)>=R} D_c(J). Thus the optimal
error has at least the claimed exponential decay rate.

For the converse fix any allowed J with H(P_J)>R. Choose joint
types converging to it. Their output types eventually have
H(P)>R_N+delta for some delta>0, so every feasible symmetric
marginal has x_P<=(N+1)^K 2^(-N delta)<=1/2 for large N.
On a label word of the chosen type the error is at least half
the probability of the selected conditional type, at least
(1/2)(N+1)^(-mK) 2^(-N D_c(J_N)).
Hence the error exponent is at most D_c(J).
The infimum with H(P)>R equals the minimum with H(P)>=R:
because R<log2 K, mix any boundary joint distribution
with an allowed joint distribution having uniform frequency
marginal (choose one supporting q for each s). Entropy concavity
gives strictly larger entropy and D_c is continuous.

For the last equality, fix an output distribution P.
For any allowed J with that output marginal,

    D_c(J)=min_pi D(J || pi_q u_q(s)),

since the additional term is D(J_Q||pi). For fixed pi,
minimizing the latter divergence over J with marginal P gives
D(P||w_pi), where w_pi=sum_q pi_q u_q: the conditional distribution
of q given s can be chosen to match the reference. This is the
relative-entropy chain rule, including infinite divergences for
zero reference masses. Minimize over pi and then over P with
H(P)>=R. QED.

## 3. Single-letter Renyi laws

For order a>0 define H_a(w)=(1/(1-a)) log2 sum_s w(s)^a,
with the continuous conventions H_1=H and
H_infinity=-log2 max_s w(s). Set

    H_a^* = max_{w in W} H_a(w).

Then the variational formulas simplify to the following.

**Theorem 5 (exact Renyi exponents).** For 0<=R<log2 K,

    E_sc(R) =
      max_{1<=a<=infinity} ((a-1)/a) (H_a^*-R),

    E_err(R) =
      sup_{0<a<=1} ((1-a)/a) (R-H_a^*).

At a=1 the contribution is zero, and the coefficient at
a=infinity in the first formula is one. The maximum in the
first formula exists by continuity on the compactified interval.
The second is stated as a supremum; for R<log2 K it is finite.

### Strong-converse derivation

For fixed tau, use (x)_+=max_{0<=theta<=1} theta x.
The objective D_c+theta H(P_J) is convex in the conditional
distribution at fixed tau: D_c is convex, and
D_c+H(P_J) is the sum of conditional cross-entropy and
mutual information, both convex in the channel at fixed input
distribution. Thus it is the convex combination of these two
convex functions. It is affine in theta, so finite-dimensional
convex minimax interchanges the conditional minimization and
the theta maximization.

For 0<theta<1, use H(P)=min_v C(P,v), where C is cross-entropy.
The conditional minimum becomes

    min_v sum_q tau_q [-log2 sum_s u_q(s) v(s)^theta],

by the Gibbs variational identity applied separately to each row.
The bracket is convex in v because v^theta is concave and
negative logarithm is decreasing and convex. To avoid singular
boundary values in minimax, first impose v(s)>=eps/K.
Replacing any v by (1-eps)v+eps/K raises the displayed objective
by at most -theta log2(1-eps), uniformly in tau, so the restriction
can be removed in the limit. Minimax over tau and v now yields

    max_tau min_v sum_q tau_q [-log2 sum_s u_q(s)v(s)^theta]
      = -log2 max_v min_q sum_s u_q(s)v(s)^theta
      = -log2 min_{w in W} max_v sum_s w(s)v(s)^theta.

The second interchange is minimax for a concave function of v
and a linear function of w. Holder's inequality (or a Lagrange
multiplier calculation on the positive support) gives

    max_v sum_s w(s)v(s)^theta
       = (sum_s w(s)^(1/(1-theta)))^(1-theta).

Taking the negative logarithm and putting a=1/(1-theta)
gives theta H_a^*. Subtract theta R and maximize over theta.
At theta=0 the contribution is zero; the limit theta->1
is H_infinity^*-R. These endpoint extensions follow from
continuity of the original compact conditional optimization
and the uniform bounds on the finite-alphabet Renyi entropies
at order infinity. This proves the first formula.

### Reliability derivation

The minimization in Theorem 4 over (P,w) has jointly convex
objective D(P||w) and convex constraint H(P)>=R.
Strict feasibility holds for R<log2 K by taking uniform P
and a strictly positive w in W (the average of all slices).
Finite-dimensional convex Lagrange duality therefore gives

    E_err(R) =
      sup_{lambda>=0} [lambda R +
        min_{P,w in W} (D(P||w)-lambda H(P))].

Here P ranges over all distributions on S, w over W.
For fixed w the Gibbs identity gives

    min_P (D(P||w)-lambda H(P))
       = -(1+lambda) log2 sum_s w(s)^(1/(1+lambda))
       = -lambda H_(1/(1+lambda))(w)

for lambda>0. At lambda=0 the value is zero. Minimizing over w
and setting a=1/(1+lambda) proves the second formula. QED.

### Relation to CCG-05

At R<H_1^*, the strong-converse exponent is strictly positive:
take tau whose mixture maximizes Shannon entropy; its conditional
minimum can be zero only when D_c=0 and H(P_J)<=R, which is impossible.
At R>=H_1^* it is zero by choosing nu_q=u_q for every tau.
The reliability exponent is strictly positive when R>H_1^*,
because zero divergence requires P=w in W and compactness gives
an attained minimum. At R<=H_1^* it is zero. Thus both exact
exponents refine the threshold in CCG-05.

The Renyi centers may depend on order. Consider two disjoint
nonzero frequency blocks of sizes 1 and 3 sharing only zero
as part of their respective slice supports. This is realized
by rank-one and rank-two linear maps on a three-dimensional
binary space; relabel the five accessible frequencies as
0,1,2,3,4. A mixture of weight p on the small slice has masses

    ((1+p)/4, p/2, (1-p)/4, (1-p)/4, (1-p)/4).

The sum of squares is

    (1-p+2p^2)/4 = 7/32 + (4p-1)^2/32.

Hence H_2^*=log2(32/7), with unique optimizer p=1/4.
At that point the Shannon derivative is positive: its sign
is the sign of log2(p_B^3/(p_0 p_A^2)), and the ratio is
27/20>1. The entropy-maximizing mixture is therefore different.
Using only the Shannon center in the two Renyi formulas would
not in general compute the required order-dependent maxima.

## 4. Scalar family: closed exponents and finite diagnostics

For the scalar-valued full-functional family of CCG-05,
K=2^r and w_*(0)=1/2, w_*(s)=1/(2(K-1)) otherwise.
The same w_* maximizes every positive-order Renyi entropy:
symmetrize nonzero coordinates, then minimize mass at zero
subject to its lower bound 1/2. This follows by majorization,
or by differentiating the sum of powers after symmetrizing.

Let K>2, d=K-1, and for 0<=R<log2 K let x_R be the unique
solution in [0,d/K) of

    H_2bin(x_R) + x_R log2 d = R,

where H_2bin is binary Shannon entropy (not order-two Renyi).
The left side is strictly increasing on that interval.
By CCG-05 the most likely frequency words are the low Hamming
weight shells, with shell size binomial(N,j)d^j. The capacity
threshold shell has relative weight tending to x_R, by the
binomial type estimates. Their w_*^N shell probabilities are
binomial(N,j)2^(-N). Hence

    E_sc(R) = 1-H_2bin(x_R),  R < H_1^*,
    E_err(R)= 1-H_2bin(x_R),  R > H_1^*.

The other exponent is zero, and both are zero at the threshold.
This follows directly from upper and lower binomial tail type
bounds; partial inclusion of the final shell does not change
the exponent, because the adjacent full shell has the same
limiting relative weight. At R=0 the zero shell alone gives
the limiting exponent one, even for subexponential capacities.
K=2 has uniform w_* and the exact fidelity L_N/2^N; its
strong-converse exponent is 1-R for R<1.

The committed verifier evaluates exact rational finite-block
fidelity through N=1024, using shell counts. Illustrative
exponents in bits per use, rounded for display:

    K     R       measured side   limiting       N=1024
      4   1.000   success          0.300017       0.301939
      4   1.875   error            0.009815       0.014514
      8   1.500   success          0.193477       0.196220
    256   4.000   success          0.041625       0.045180
    256   5.500   error            0.011999       0.015627

The finite probabilities are exact integers divided by integers.
The logarithms and root estimates in this diagnostic table use
floating point and are not interval-certified. The mathematical
asymptotic proofs do not rely on the observed convergence.

## 5. Reproduction, boundaries and next targets

Run from this directory with Node.js 18+:

    node types06.js > regenerated06.json
    cmp types06_receipt.json regenerated06.json

The dependency-free verifier independently enumerates ambient
frequency words for 235 small input words and compares their
histograms with grouped conditional counts. It performs 849
type-mass checks, 471 finite-capacity bracket checks, comparisons
against 171 exact scalar LP values and 92 exact full-support LP
values, and 8,384 rational checks of the unequal-disjoint
order-two Renyi identity. It reports 20 scalar finite-block
exponent diagnostics at N=32,128,512,1024. Some checks overlap:
the scalar and full-support comparisons are subsets of the
budget checks. The script uses BigInt for the finite probability
and marginal comparisons.

The general exponent theorems are mathematical derivations from
the CCG-04 clean fidelity theorem, elementary multinomial bounds,
finite convex minimax, and relative-entropy calculus. Their
novelty relative to classical universal source coding and
quantum channel simulation has not been audited. In particular,
the operational reduction to the CCG clean oracle is part of
the claim and must be checked separately from the known
classical large-deviation techniques.

The finite expected-communication clean problem for arbitrary
families is still open in this program; CCG-05 supplies its
asymptotic first-order rate. Exact nonlattice matrix-space
minima beyond the previously solved cases also remain open.
The type reduction and reliability laws do not price the
local gate count, memory, classical transcript, latency, or
physical quantum communication. They do not imply a Shor
resource reduction, deployed cryptographic hardness result,
or improvement beyond the BM-02 one-half circuit threshold.
No device experiment, Lean build, or independent proof
certification was performed.
