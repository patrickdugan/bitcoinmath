# CCG-02: Linear slice floor and two-input coherent communication

Status: mathematical proof manuscript; finite checks run, Lean and independent review outstanding. All matrices below are generic binary matrices.

## 1. Fixed-slice rank

Let M=Mat_n(F2), d=n^2, W=M x M, n>=1, and let

    B((A,B),(C,D)) = AD+CB,
    s(V)=max_{q in V} rank(B(-,q)|V),
    s_*(n,h)=min_{codim V<=h} s(V).

Here h is a nonnegative integer.

**Lemma (known anticode bound).** A linear subspace P of M whose elements have rank <=r has dimension <=nr. For r<n, identify M with the binary endomorphisms of F_(2^n). The linearized polynomials sum_{i=0}^{n-r-1} a_i x^(2^i) form a space of dimension n(n-r): a nonzero polynomial has at most 2^(n-r-1) roots, so evaluation is injective and its rank is >=r+1. This space intersects P trivially. The dimension bound follows; r=n is immediate. This is the Flanders/Meshulam anticode bound via Delsarte-Gabidulin codes (see Theorem 2.7, DOI 10.1007/s10623-023-01188-7).

**Theorem 1.** s_*(n,h)>=max(0,d-h).

Proof. Given V of codimension H<=h, let U={A:(A,0) in V} and P be the projection onto the second matrix. Write h_A=d-dim U, h_B=d-dim P. Rank-nullity gives H=h_A+h_B. The lemma gives D in P of rank r>=ceil(dim P/n). Choose C with q=(C,D) in V. The slice on pure first components sends A to AD. Right multiplication by D on M has rank nr; restriction to U loses at most h_A. Thus s(V)>=nr-h_A>=d-H. In fact the lower bound is d-H+(h_B mod n). Exchanging and transposing components gives the analogous other-projection bound. QED.

For 0<=h<=d, this floor dominates the CCG-01 square-extraction floor (n-floor(sqrt h))^2: if a=floor(sqrt h)<n, then h<=a^2+2a and the difference is >=2a(n-a-1)>=0. At h=d both vanish. Track 19 still supplies a stronger *kind* of certificate: an embedded multiplication tensor rather than one slice.

**Theorem 2.** s_*(n,h)=d if 2h<=n. More generally an individual V has s(V)=d when h_B<n and H+h_A<=n.

Proof. The lemma supplies an invertible D in P. Choose C uniformly in its affine fiber C0+U. Let T=V^perp under the trace pairing tr(XA)+tr(YB). A deficient slice has a nonzero annihilator F with (DF,FC) in T. Its first component annihilates U, leaving at most 2^h_A-1 possible nonzero F. For each, the admissible second component is empty or a coset of P^perp (dimension h_B). The image of C0+U under C->FC has dimension >=n rank(F)-h_A. Hence the probability of this bad event is <=2^(H-n). The union bound (2^h_A-1)2^(H-n)<1 gives a good C. For 2h<=n the two hypotheses hold automatically. QED.

**Corollary (exact lattice).** For 0<=k<=n,

    s_*(n,nk)=n(n-k).

Restrict B to its first c=n-k columns, leaving A unrestricted. All outputs lie in those c columns and q=(I,0) achieves rank nc. This matches Theorem 1. For h>=d use M x {0}, giving zero. For n>=2 and 0<=h<d, combining with CCG-01 gives

    max(2,d-h) <= s_*(n,h) <= n(n-floor(h/n)).

Theorem 2 and CCG-01 solve additional nonlattice cases; other cases remain open.

## 2. Two unknown quantum inputs

Alice holds p, Bob holds q, both supported on computational labels in V. Bob also holds a matrix register. Consider either the clean isometry

    |p>|q>|0> -> |p>|q>|B(p,q)>

or the stronger XOR unitary

    |p>|q>|z> -> |p>|q>|z+B(p,q)>.

Both must preserve coherence, including correlations with reference systems. Arbitrary local instruments and adaptive classical communication are free. Initial shared resources have Schmidt number <=2^e. A worst-case budget b counts logical qubits crossing the cut in either direction in each branch. No extra quantum resource is free.

Define the alternating scalar form omega_F(p,q)=tr(F B(p,q)), and

    S(V)={omega_F(-,q)|V : F in M, q in V} as a set in V*,
    K=|S(V)|,
    R(V)={p in V : B(p,q)=0 for all q in V},
    t(V)=dim V-dim R(V).

The linear span of S is R(V)^perp by duality; S itself need not be a subspace.

**Theorem 3 (frequency-support lower bound).** Either exact interface requires e+b>=log2 K. For the XOR interface a product-input test has squared fidelity bounded by min(1,2^(e+b)/K).

Proof for XOR. Alice prepares the uniform superposition over V. For each ell in S choose a representative (q_ell,F_ell). Bob prepares the uniform superposition of the orthogonal states |q_ell>|chi_F_ell>, with chi_F the Fourier character z->(-1)^tr(Fz). The ideal XOR operation applies the phase (-1)^ell(p). The resulting state is the uniform sum of |chi_ell>_Alice |q_ell>|chi_F_ell>_Bob over distinct ell. Both families are orthonormal; the state is maximally entangled of Schmidt rank K. Apply the branchwise Schmidt-number and fidelity argument in CCG-01.

Proof for clean evaluation. Start with uniform p and q, blank output. Fourier transform Bob's output. Group terms (q,F) by the character ell=omega_F(-,q)|V. The Alice character states are orthogonal, and the grouped Bob vectors have disjoint support in the (q,F) basis. The squared Schmidt coefficients are w_ell=#{(q,F) yielding ell}/(|V| 2^d). Every ell in S has positive weight. This gives Schmidt rank K and the exact lower bound. For approximate clean evaluation the same test has fidelity at most the sum of the largest min(floor(2^(e+b)),K) weights: project onto a rank-limited left Schmidt support and apply Cauchy-Schwarz, then mix over refined branches. Its spectrum need not be flat. QED.

**Theorem 4 (quotient upper bound).** Either interface can be implemented with b<=t(V) and no shared entanglement; with integer e available EPR pairs, b<=max(0,t(V)-e).

Proof. Choose a linear quotient coordinate u:V->F2^t with kernel R(V). Alice coherently computes u(p) into a fresh register and sends it (or teleports up to e qubits). Bob computes the output addition using this coset and q. Bob measures the copy in the Hadamard basis. The outcome m is uniform and induces only the phase (-1)^(m dot u(p)). A classical message to Alice lets her remove the phase locally. This preserves the specified inputs and output, including reference correlations. QED. Local computation and classical communication are unpriced in this theorem; no gate-efficiency claim follows.

**Theorem 5 (exact two-input minimax lattice).** Let C_*(n,h) minimize the exact unassisted worst-case quantum communication cost over codim V<=h. For either interface,

    max(0,2(d-h)) <= C_*(n,h) <= 2n max(0,n-floor(h/n)),
    C_*(n,nk)=2n(n-k),  0<=k<=n.

Proof. omega_I is nondegenerate on W by the trace pairing. On V of codimension H its radical V intersect V^perp has dimension <=H. Its rank is at least 2(d-H), so S contains a subspace of that dimension. Apply Theorem 3. For an upper witness, restrict A=[0,A1] to have its first k columns zero and leave B=[B0;B1] arbitrary. Active inner dimension c=n-k. The polarization depends only on A1,B1,C1,D1. Its common radical consists exactly of free B0 directions, as varying either active block detects a nonzero counterpart. This includes c=0. Thus t(V)=2nc, codimension nk, and Theorem 4 matches the lower bound. For other h<d use k=floor(h/n); for h>=d use k=n. QED.

For integer e and a freely chosen shared state within the budget, the exact lattice cost is max(0,2n(n-k)-e), using EPR pairs and teleportation.

## 3. Equal codimension, different resource vectors

Call the output-column restriction on B V_out, and the inner-index restriction on A V_in. Both have codim h=n(n-c).

For V_out, s(V_out)=nc. Write B=[B0,0], D=[D0,0] and let J be the first c rows of F. The dual frequency has coordinates (X,Y)=(D0 J,J C) under the nondegenerate trace pairings with A and B0. Thus rank X<=c. Conversely given any such X and arbitrary c x n matrix Y, choose a full-row-rank J whose row space contains the row space of X. Solve D0 J=X and J C=Y; both q components are unrestricted in their active coordinates. Therefore

    |S(V_out)|=2^(nc) N_(<=c)(n),

where N_(<=c)(n) counts binary n x n matrices of rank <=c. The rank-j count is product_{i=0}^{j-1} (2^n-2^i)^2/(2^j-2^i), by full-rank factorizations modulo GL_j. For c>0 the common radical is zero: varying A forces D=0 and varying B0 forces C=0. Thus t(V_out)=d+nc. At c=0 both support logarithm and quotient dimension are zero. For c=n-1, n>=2, more than half of all matrices are singular, since the invertible fraction is product_{i=1}^n(1-2^(-i))<1/2. Hence ceil(log2 |S(V_out)|)=d+nc. The exact unassisted two-input cost is 2d-n at h=n.

For V_in, the exact two-input cost is 2nc from Theorem 5. Its slice is the sum of the spaces {A1 D1} and {C1 B1}. If rank(C1)=a and rank(D1)=b, the dimensions are na and nb, and their intersection has dimension ab (columns and rows constrained independently). The rank n(a+b)-ab is maximized at a=b=c, achievable simultaneously. Thus s(V_in)=2nc-c^2.

At h=n, n>=2, the exact costs are

    V_out: fixed-slice d-n, two-input 2d-n.
    V_in:  fixed-slice d-1, two-input 2d-2n.

A restriction minimizing worst fixed-slice cost can therefore be worse by n communicated qubits for unknown coherent inputs. The classical codimension does not determine the resource vector of an individual V.

## 4. Verification and scope

Finite JavaScript tests run in the research environment: 10 linearized polynomial code spaces (70,500 nonzero codeword checks), 66,066 matrices enumerated by rank across n=1..4, 14 structured restriction pairs, and 512 seeded subspace fixtures (64 full-rank existence cases; 96 exact frequency-support brackets). Structured frequency supports were enumerated at n<=3; full fixed-slice maxima at n<=2. Random fixtures may repeat and do not establish exact nonlattice minima. The recorded sampled slice ranks are constructive lower witnesses, not global maxima. The n=4 support counts use the proved formula rather than enumerating all frequencies. CCG-01 supplies exhaustive subspace enumeration at n<=2.

These arguments are ordinary algebra and quantum information theory; no Lean verification or independent proof review has been completed. The work gives no reduction from Shor, ECDLP, deployed systems or a particular hardware architecture to this oracle. Nonlattice minima, gaps between support and quotient costs, variable branch budgets and simultaneous time/space accounting remain open.
