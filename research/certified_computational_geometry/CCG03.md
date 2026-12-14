# CCG-03: Exact coherent oracle cost, optimal fidelity, and adjacent lattice frontiers

Status: mathematical proof manuscript with finite exact checks; Lean kernel verification and independent mathematical review outstanding.

This continues CCG-02 on generic binary matrix pairs. The frequency-support lower bound is now tight for every subspace. An explicit phase protocol gives the matching upper bound. A second result classifies all equality spaces for the universal codimension lower bound and settles a further family of codimensions. The communication model prices logical qubits, permits free local computation and classical communication, and assumes the input is independent of the initial shared resource.

## 1. Exact communication for arbitrary frequency support

Retain CCG-02's notation M=Mat_n(F2), W=M x M, V<=W and

    B((A,B),(C,D))=AD+CB,
    omega_F(p,q)=tr(F B(p,q)),
    S(V)={omega_F(-,q)|V : F in M, q in V},
    K=|S(V)|.

Let b be the worst-case number of qubits crossing the Alice/Bob cut in either direction, and e an integer >=0. The initial shared state can be chosen freely subject to Schmidt number <=2^e. The input p belongs to Alice, q and the output register to Bob. The two interfaces are the clean isometry with blank output and the full XOR unitary from CCG-02. All coherence, including with external references, must be retained.

**Theorem 1.** For either exact interface the optimal cost is

    b_min(V,e) = max(0, ceil(log2 K)-e).

Proof. The lower bound is CCG-02 Theorem 3. For the upper bound, write the output register in its Fourier basis chi_F. In that basis the full XOR unitary is the diagonal phase (-1)^ell(p), where ell=omega_F(-,q)|V. Choose a public injective encoding i:S(V)->{0,1}^l with l=ceil(log2 K).

Bob computes i(ell) coherently from his q,F registers into an l-qubit copy. He sends the copy to Alice, teleporting up to e of these qubits using the chosen shared EPR pairs. Alice applies the phase (-1)^ell(p), controlled by the copy. She then measures that copy in the Hadamard basis. Outcome m induces only the known phase (-1)^(m dot i(ell)) on Bob's original q,F coordinates, and is uniform on the l-bit strings. Alice sends m classically. Bob removes this phase locally and returns the output register from its Fourier basis. Linearity proves the desired unitary on arbitrary joint input states and references. Restricting the initial output to zero implements clean evaluation as well. K=1 gives a local operation with zero communicated qubits. QED.

The previous quotient upper bound t(V) is unnecessary when S is sparse. The protocol sends a label of a Fourier functional, which may be nonlinear in Bob's input. It makes no claim of efficient local lookup, circuit size, classical transcript length or energy.

## 2. Exact worst-case squared fidelity for XOR

Let e,b be nonnegative integers. Define the performance of an approximate XOR protocol as the infimum, over pure inputs including arbitrary reference systems, of the squared fidelity between the ideal pure output and the actual output after locally discarding workspace. The initial shared resource is chosen as above, and b is a worst-case communication cap.

**Theorem 2.** The maximum achievable worst-case squared fidelity is exactly

    F_opt(V;e,b) = min(1, 2^(e+b)/K).

Proof of upper bound. CCG-02's product test yields an ideal maximally entangled state of rank K; its Schmidt-number argument bounds fidelity by 2^(e+b)/K (capped at one).

Proof of achievability. Let L=min(K,2^(e+b)). If L=K, apply Theorem 1. Otherwise label the K distinct frequencies, and let P_T project Bob's original q,F coordinates onto labels in T, for each L-element subset T of the label set. Bob applies the local instrument with Kraus operators

    M_T=P_T/sqrt(binomial(K-1,L-1)).

The operators satisfy sum_T M_T^* M_T=I because each label occurs in exactly binomial(K-1,L-1) subsets. Bob sends T classically, and the two laboratories implement the exact phase protocol from Theorem 1 on that branch using an injective local label encoding of length ceil(log2 L)<=e+b. The required phase is diagonal in the P_T decomposition, so it commutes with the instrument. After discarding the outcome, the total channel equals ideal XOR composed with dephasing on Bob's frequency label. Diagonal blocks are preserved. Distinct labels retain the fraction

    gamma=(L-1)/(K-1)

of their coherence: the ratio of pair inclusions to single inclusions is binomial(K-2,L-2)/binomial(K-1,L-1), with zero for L=1.

For any pure input including references, let p_i be the squared norm of its component in label i, so sum p_i=1. The output fidelity is exactly

    gamma + (1-gamma) sum_i p_i^2 >= gamma+(1-gamma)/K=L/K.

Equality holds at uniform label weights. This attains the upper bound. K=1 is trivial. QED.

The same construction guarantees this fidelity for the clean interface, but the maximally entangled upper-bound test in CCG-02 uses arbitrary Fourier input on the output register. We make no claim that the approximate clean optimum equals the XOR optimum.

### Expected communication extension

For fixed e and any integer branch cap Bmax, the optimal worst-case squared XOR fidelity under a worst-case expected-communication constraint E[b]<=mu is the upper concave envelope of the points

    (j,min(1,2^(e+j)/K)),   j=0,...,Bmax

with cost at most mu. Equivalently maximize sum_j w_j min(1,2^(e+j)/K) subject to sum_j w_j=1, w_j>=0, sum_j j w_j<=mu.

For the upper bound use the same product test: conditioned on a fully refined positive-weight branch of actual cost j, its reduced state has Schmidt number at most 2^(e+j), hence its conditional fidelity is bounded by the stated point. Average over branches. The test distribution obeys the worst-case expected-communication cap. Conversely, choose j by independent shared classical randomness and execute Theorem 2 at budget j; its communication is at most j and fidelity at least the stated point on every input. This proves equality. One can achieve an optimum by mixing at most two budgets, by the two linear constraints of the finite LP. No runtime or memory-time conclusion follows without a timing contract.

## 3. Classification of equality in the codimension floor

Assume n>=2 and d=n^2. Let H=codim V<=d and define the common radical

    R={p in V : B(p,q)=0 for all q in V}.

Let perp denote orthogonality under omega_I. CCG-02 established b_min(V,0)>=2(d-H). The following classifies equality.

**Theorem 3.** Equality b_min(V,0)=2(d-H) holds if and only if there are subspaces E of row vectors and J of column vectors, with E annihilating J, such that

    V={(A,B): every row of A annihilates J,
              every column of B is annihilated by E}.
    H=n(dim E+dim J).

These are restrictions of the inner index, up to linear basis changes and the allocation of the removed inner dimensions between the two factors.

Proof of necessity. Put r0=2(d-H). For any invertible F, omega_F is nondegenerate on W; its restriction to V has rank at least r0. In particular the linear image S_I of q->omega_I(-,q)|V lies in S and has size >=2^r0. Equality of communication cost and Theorem 1 force |S|<=2^r0. Consequently S=S_I, rank omega_I|V=r0, and

    R=ann(S)=V intersect V^perp=V^perp,

where the last equality follows because both spaces have dimension H. Thus V is coisotropic under omega_I.

For any F in M, define T_F(A,B)=(FA,BF). Then

    omega_I(T_F p,q)=omega_F(p,q).

Since R annihilates every omega_F on V, T_F(R) lies in V^perp=R. We classify subspaces invariant under all T_F. For F,G in M,

    (T_F T_G-T_(FG))(A,B)=(0,B(GF-FG)).

Over F2 minus equals plus. Choose F=E_ii and G=E_ij for i!=j, where E_ij are matrix units. Invariance gives (0,B E_ij) in R; applying T_(E_ji) gives (0,B E_ii) in R. For each i choose j!=i and sum over i. Thus (0,B) belongs to R and so does (A,0). Hence R splits.

The first summand is stable under arbitrary left multiplication and therefore consists of all matrices whose rows lie in one subspace E: matrix units isolate and relocate individual rows, and linear combinations give every such matrix. The second summand is stable under arbitrary right multiplication and consists of all matrices whose columns lie in a subspace J by the analogous column argument. R has dimension n(dim E+dim J).

Since V=R^perp, testing arbitrary isolated rows and columns shows that V has exactly the form in the theorem. The inclusion R<=V forces every row in E to annihilate every column in J. QED necessity.

For sufficiency, take such E,J. Let R0 be the product of all matrices with rows in E and all matrices with columns in J. The trace pairing gives V=R0^perp and R0<=V. Moreover for p in R0 and q in V both products in B(p,q) vanish, hence R0<=R. Since omega_I is nondegenerate, R<=V^perp=R0. Thus the common radical has dimension H and the quotient upper bound of CCG-02 gives b<=2(d-H). The lower bound matches. QED.

The n>=2 hypothesis is essential to the splitting proof. For n=1 a mixed scalar line can be isotropic and nonsplit. The scalar communication frontier was already solved in CCG-02.

## 4. New exact adjacent lattice costs

Let C_*(n,h) be the minimax unassisted cost from CCG-02, for either exact interface. If 0<=h<d and n does not divide h, then

    C_*(n,h) >= 2(d-h)+1.

Indeed an admissible V of strictly smaller codimension already pays at least 2(d-h)+2. At exact codimension h, equality in the old lower bound would require h divisible by n by Theorem 3.

Write h=nk+j, 0<=j<n, 0<=k<n. Restrict the first k columns of A to zero, then impose j independent coordinate constraints on its remaining active columns. The original nk-dimensional inactive-row space of B remains in the common radical, so the quotient dimension is at most 2n(n-k)-j. This yields

    2(d-h)+1 <= C_*(n,h) <= 2n(n-k)-j  (1<=j<n).

The bounds coincide for j=1, giving the exact new frontier

    C_*(n,nk+1)=2n(n-k)-1,   n>=2, 0<=k<n.

Together with the lattice result and zero frontier at h>=d, this completely solves n=2, with costs 8,7,4,3,0 at h=0,...,4. With e freely chosen EPR pairs, subtract e and truncate at zero; minimization commutes with that monotone function.

At a lattice budget nk<=d, every minimizing subspace has exact codimension nk and is classified by Theorem 3: a smaller codimension would have strictly larger cost. At budgets h>=d, other zero-cost spaces may also fit the larger budget.

## 5. Evidence and limitations

Run:

    node frontier03.js > regenerated03.json
    cmp frontier03_receipt.json regenerated03.json

The dependency-free code enumerates all 417,204 subspaces at n=1,2 and their exact frequency-support cardinalities, including cost histograms and every equality case at codimension <=d. It independently verifies Gaussian counts, the radical dimension, module stability and the splitting condition at n=2. The n=1 case is explicitly exempted from the splitting condition. It checks 13 structured spaces at n=2,3, enumerating their frequency supports, and verifies all L-element subset incidence counts at K=2,...,10 along with 1,209,640 exact discrete probability-vector fidelity checks. These tests do not simulate an actual quantum device or exhaust subspaces for n>=3.

The paper proofs are independent of these finite tests. The previous CCG-02 quotient upper bound can now be replaced by exact frequency-support cost for arbitrary V. The new classification concerns the specific polarized bilinear oracle and the chosen LOCC model. It does not establish tensor-rank lower bounds for BM-02, unrestricted circuit complexity, ECDLP hardness, Shor resource estimates or physical costs. Those would require further reductions. Nonlattice minima for j>=2, approximate clean evaluation, gate-efficient implementations and Lean formalization remain open. Literature priority has not been audited.
