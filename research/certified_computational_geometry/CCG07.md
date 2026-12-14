# CCG-07: Constructive scalar block protocols with charged local resources

Status: mathematical construction and exact classical regression. No compiled
quantum circuit, hardware execution, Lean kernel proof or independent proof
review has been performed.

CCG-04--06 price communicated logical qubits and initial entanglement while
allowing arbitrary local computation and classical communication. Here we
give an explicit implementation of the exact finite-block fidelity frontier
for the full-functional scalar family. In this special case the exponentially
large subset instrument can be replaced by a cyclic interval in one Hamming
shell. Neither its classical description nor its local arithmetic requires
enumerating the frequency alphabet or all frequency words.

## 1. Model and notation

Work in the normal form p_i,q_i in F2^r, for i=1,...,N, with r,N>=1.
The clean task preserves both inputs and writes the N scalar inner products

    z_i = p_i dot q_i

into Bob's initially blank output. The inputs may be coherently superposed
or entangled with each other and external references. Local basis changes
from a different full-functional scalar family to this normal form are
outside the implementation count. The initial shared state is independent
of the input. We may consume up to e integer EPR pairs. Classical
communication is allowed in both directions.

Set K=2^r, D=K-1 and let ell_i=F_i q_i for the Fourier bit F_i of the
scalar output. Identify each r-bit frequency with an integer in [0,K).
For ell=(ell_1,...,ell_N), its weight is the number of nonzero entries.
The shell of weight j has size

    M_j = binomial(N,j) D^j,       A_j = sum_{i<j} M_i.

Choose any integer label capacity 1<=L<=K^N. For the fixed quantum
resource cap of CCG-05 choose L=min(K^N,2^(e+b)). Let w be the least
index with A_w+M_w>=L. Put a=L-A_w, M=M_w and l=ceil(log2 L).
Thus 1<=a<=M. The scalar finite-block optimum proved in CCG-05 is

    g_N = 2^(-N) [sum_{j<w} binomial(N,j) + a/D^w].

The following implementation attains it, including when a is only a
small fraction of the last shell.

## 2. A compact optimal subset family

Fix a public lexicographic ordering of words within each shell. Index
the boundary shell by 0,...,M-1. For z in [0,M) let T_z consist of all
words of weight less than w and the cyclic interval

    {z,z+1,...,z+a-1} mod M

of boundary-shell indices. Thus |T_z|=L. With z uniform, the inclusion
marginal of a word of weight j is

    x_j = 1 for j<w,  a/M for j=w,  0 for j>w.

This is exactly the optimal primal marginal from the scalar shell theorem
in CCG-05. A subset description requires just m=ceil(log2 M) bits rather
than a list of its L elements. If a=M, the subset is independent of z,
and we use z=0 with no offset message.

For a fixed q word write t=wt(q). Under uniform Fourier bits, wt(ell)
has distribution Binomial(t,1/2). Define

    g_t = 2^(-t) [sum_{j<w} binomial(t,j) + (a/M) binomial(t,w)]

with binomial coefficients outside their valid range equal to zero.
Then g_t>=g_N>0 by coupling with extra independent Bernoulli trials.

### Preparing the joint offset/Fourier register without a subset list

Bob coherently prepares F, conditional on q, with squared amplitudes

    Pr(F | q) = 2^(-N) x_wt(ell) / g_t.

For a nonzero-amplitude word of weight less than w, prepare a uniform
offset z in [0,M). For a word of weight w with shell index s, prepare a
uniform integer v in [0,a), then set z=(s-v) mod M. This is reversible
given s: on the full valid modular range it is a permutation, extended
by the identity on unused binary codes. All rank and arithmetic workspace
is erased. The joint squared amplitudes are therefore exactly

    Pr(F,z | q) = 1/(2^N M g_t) if ell in T_z, and zero otherwise.

All amplitudes are chosen nonnegative. This preparation requires only
the public shell counts, q, F and integer-range preparations. When a=M
we omit the offset register, with Pr(F|q)=2^(-N)/g_t on the selected
full shells.

Bob measures the offset and sends it classically to Alice. The register
is measured, rather than treated as an extra coherent message. Conditional
on the result, encode ell by its index in T_z using l bits. Bob sends
this code coherently to Alice, teleporting at most e of its qubits.
Alice applies the phase (-1)^(sum_i p_i dot ell_i) controlled by the
decoded word and erases the decoded copy. She measures the code in the
Hadamard basis and sends the l outcome bits back to Bob. Bob computes
the same code locally to correct the resulting phase and uncomputes it.
Finally Bob changes the Fourier output into the computational basis.

### Theorem 1 (correctness and exact resource optimum)

The protocol attains worst-case squared fidelity g_N for every joint
input, including reference correlations. Its communication charges are

    quantum:   max(0,l-e) transmitted qubits, Bob -> Alice;
    EPR pairs: e'=min(e,l) consumed;
    classical: at most m_eff+l+2e' bits,

where m_eff=m if a<M and m_eff=0 if a=M. The classical bits are the
offset, the Hadamard erasure outcome and the two teleportation correction
bits per teleported qubit. Public parameters and a pre-agreed enumeration
are assumed; they require no per-call message. With exact preparation,
all measured-register correction branches preserve the specified phase
on their surviving support.

Proof. Decompose any normalized pure input into q components with squared
norms rho_q, allowing arbitrary other reference and Alice registers. Let

    a_q(z) = |{F: F_i q_i in T_z}| / 2^N,

where the membership notation is for the full word (F_i q_i)_i.
Its average over z is g_t. Relative to the ideal output, each unnormalized
offset branch is the projection of its Fourier register onto the allowed
words, with a q-dependent amplitude factor 1/sqrt(M g_t).
The phase and correction operations above are exact on this projection.
Its inner product with the ideal output is

    M^(-1/2) sum_q rho_q a_q(z)/sqrt(g_t).

The final mixed-output squared fidelity is the sum of squares of these
overlaps. Jensen's inequality gives at least

    (sum_q rho_q sqrt(g_t))^2 >= g_N.

For a=M the same argument holds with a single offset. Conversely use
the product test with Alice uniform and q independently uniform on the
nonzero functionals at every slot. The ideal squared Schmidt coefficients
are the product of the scalar distribution of CCG-05. The top-L bound
is exactly g_N, so the attained fidelity is optimal. One can also check
equality for this protocol directly: the average a_q(z) over all-active
q words is g_N for every offset z, by permutation symmetry within each
weight shell.

The phase code has exactly l bits and is reversible on its valid
range. Teleportation uses e' EPR pairs and 2e' classical bits; measuring
the code in the Hadamard basis gives the l-bit phase correction.
Thus no further quantum transmission is required. QED.

This theorem prices a particular constructive protocol. It does not
claim that its classical message length or local gate count is optimal.

## 3. Local preparation and ranking circuits

We now charge elementary local operations. The model permits NOT, CNOT,
Toffoli, Hadamard, controlled-Z and controlled arbitrary single-qubit
rotations (or their equivalent elementary decomposition). Arbitrary
rotation angles in the exact version are public constants. We count these
as gates separately from Boolean arithmetic. No ideal QRAM, exponential
lookup table or arbitrary multi-qubit unitary is treated as a unit-cost
operation.

Let W=Nr+1. Shell counts and code indices fit in W bits. Weighted
preparation counts may require W+N bits, which is O(W) because r>=1.

### Conditional Fourier state preparation

First compute the active flags 1[q_i!=0] and their total t in binary.
Keep counters for the remaining active positions and used nonzero
frequency weight j. For t' remaining active positions define the
integer completion weight

    C(t',j) =
      M sum_{i: j+i<w} binomial(t',i) + a binomial(t',w-j).

It obeys C(t',j)=C(t'-1,j)+C(t'-1,j+1) for t'>=1, with boundary
C(0,j)=M, a, or 0 according as j<w, j=w, or j>w.
At an inactive position use a Hadamard on its fresh Fourier bit.
At an active position, rotate its fresh bit from zero to one with
probability

    C(t'-1,j+1)/C(t',j),

then update t' and j reversibly. Unreachable zero denominators are
handled by a fixed identity rotation. The product of the conditional
probabilities gives exactly the desired distribution of F. Counters
and flags can be uncomputed from q,F after preparation; no copy of the
input or its active pattern is measured.

There are at most (N+1)^2 public counter pairs. A simple circuit loops
over these pairs at each position, compares the two binary counters
and the active flag, applies the appropriate controlled rotation, and
uncomputes the comparison. This uses at most N(N+1)^2 arbitrary
controlled rotations plus O(N^3 log(N+1)) Boolean/Clifford gates for
controls and counters. Controlled Hadamards at inactive positions
add O(N) constant-size local operations. The table stores two rational
counts per pair, or O(N^2 W) classical bits, together with the public
rotation specification. We charge storage for the table, and compile
it as ordinary constant controls, rather than assuming coherent lookup
at unit cost.

### Uniform integer range preparation

A uniform superposition over [0,B) for any positive B fits in
ceil(log2 B) qubits, or can be padded to a wider fixed register.
Consider the binary prefix tree. At each depth the prefixes below
the boundary represent complete subtrees and receive Hadamards;
at most one prefix represents a partially filled subtree.
On that prefix a rotation chooses the children proportional to their
leaf counts. Prefixes above the boundary are unreachable. Comparisons
to the public boundary prefix and a controlled rotation suffice at
each depth. The product of the conditional probabilities is 1/B
on every allowed word. This gives O(W) arbitrary rotations and
O(W^2) elementary Boolean/Clifford gates. It applies to B=M or a.
A control on the boundary-weight flag chooses the two preparations
in Section 2.

### Lexicographic shell ranking

For a suffix of length k with j nonzero positions put

    B(k,j)=binomial(k,j) D^j.

At a position with k positions remaining after it, the zero digit
has a block of B(k,j) completions, while each nonzero digit has
B(k,j-1) completions. Given a digit u>0, add

    B(k,j)+(u-1) B(k,j-1)

to the shell rank, then decrement j. A zero digit adds nothing.
This computes the lexicographic rank s. To invert, compare a rank
with B(k,j); choose zero if it is below that boundary. Otherwise
subtract the boundary, divide by B(k,j-1) to obtain the nonzero
digit index, take the remainder as the new rank, and decrement j.
At reachable nonzero branches the divisor is positive. The number
of iterations is N, independent of K^N.

For words of weight j<w use code A_j+s. For a boundary-shell word
use code A_w+((s-z) mod M). The latter is valid precisely when its
modular index is less than a. Decode by locating the shell from
the A_j boundaries, undoing the cyclic shift if needed and unranking.
For invalid binary labels prescribe any total extension before
reversible compilation. Those labels are never populated by the
protocol.

### Theorem 2 (polynomial local resource bound)

Using ordinary bit arithmetic and no QRAM, the entire protocol
above has constructive upper bounds

    local Boolean/Clifford gates: O(N W^2 + N^3 log(N+1)),
    arbitrary controlled rotations: O(N^3 + W),
    local coherent workspace: O(W^2) qubits at each party,
    public classical count tables: O(N^2 W) bits.

The workspace bound excludes the supplied input registers and
initial EPR registers, which can be counted separately; local
output/code/offset registers are O(W) and can be included without
changing the bound. The communication counts in Theorem 1 are
separate charges.

Proof of the arithmetic accounting. Precompute B(k,j) and A_j
with O(N^2 W) bits; the preparation counts have the same order.
For each of the N rank/unrank steps, table selection can compare
the current j to every allowed value and copy the indicated
W-bit constant by controlled bit operations. This costs
O(N(W+log(N+1))) Boolean gates. Addition, comparison,
schoolbook multiplication and binary long division of W-bit
integers have Boolean circuits of size O(W^2): in particular
long division uses O(W) conditional subtract/compare steps on
O(W)-bit words. The modular shifts use comparison and subtraction.
Since W>=N, the per-step bound is O(W^2); the overall rank or
unrank computation costs O(NW^2). Computing ell_i=F_i q_i and
applying the phase require O(Nr) further bit operations.
Only a constant number of rank/unrank evaluations and inverse
evaluations are needed for offset preparation, code transmission,
local decoding and correction.

To make the bit computations reversible, evaluate each step
with fresh work bits, copy its next O(W)-bit state and uncompute
its work. A Boolean circuit of size O(W^2) uses O(W^2) work bits
under the elementary compute-copy-uncompute construction.
Keep the O(NW) step states until the final result is copied,
then reverse the steps. Since NW=O(W^2), this bounds peak
arithmetic workspace by O(W^2), not O(NW^2). Its reversible
gate count is within a constant factor of the forward computation.
Preparation counters and prefix comparisons fit within this
workspace. Combining with the controlled state preparations
establishes the displayed bounds. QED.

This is a conservative existence construction, not a transpiler
report. In particular the exact baseline can send the Nr-bit
frequency word directly using O(Nr) bit operations, so the
communication-saving protocol may increase local compute
substantially. The bounds do not show a reduction in total
physical runtime or coherent qubit-time.

If arbitrary rotations are replaced by approximate elementary
gate sequences, an explicit precision contract is needed.
For a total of G approximate local unitary operations, each
within operator norm eta/G of its prescribed unitary, a
telescoping channel trace-distance bound gives total trace
distance at most eta, including the classical outcomes under
the controlled feed-forward circuit. The output squared fidelity
to a pure target can consequently decrease by at most eta.
This statement assumes the rest of the operations, measurements
and communications are exact; it is not a fault-tolerance or
T-count estimate. Neither synthesis nor a numerical angle-error
audit has been run.

## 4. A deterministic full-shell variant

For target squared fidelity f in (0,1], choose the smallest w
with the Binomial(N,1/2) cumulative probability through w at
least f. Include the entire boundary shell, so

    L_full=A_w+M_w, l_full=ceil(log2 L_full).

It attains the target with no offset register or offset message.
Theorem 1 then uses l_full-e' transmitted qubits and l_full+2e'
classical bits, with e'=min(e,l_full).

Let l_opt be the exact optimal combined integer resource budget
from CCG-05. For w>=1, the target exceeds the probability through
w-1, so 2^l_opt>A_w. Therefore

    0<=l_full-l_opt
      <=ceil(log2(1+D (N-w+1)/w)).

Indeed (A_w+M_w)/A_w<=1+M_w/M_(w-1) and the shell ratio is
D(N-w+1)/w. For w=0 both costs are zero. For a fixed target
f strictly between zero and one, w/N tends to 1/2 by the law
of large numbers, so the integer overhead is at most r+1
for all sufficiently large N at fixed r. The full-shell
variant is also an exact optimal integer communication budget
whenever l_full=l_opt, though it need not attain the maximal
fidelity available at that budget.

### Exact finite resource examples

The following table compares the minimum integer quantum
budget from CCG-05 to this deterministic full-shell
implementation at N=128, target fidelity 99%, e=0.

    r   exact oracle    optimal   full-shell   offset-free classical
     2       256           244        244              244
     4       512           421        422              422
     8      1024           736        736              736
    16      2048          1352       1353             1353

At r=8, the optimal fractional-shell protocol at 736 qubits
has worst-case fidelity 0.991665... and its cyclic-offset
implementation transmits at most 1480 classical bits
(744 for the offset, 736 for erasure). The deterministic
full-shell protocol attains 0.991664... with the same
736 quantum qubits and just 736 classical bits. Thus the
large local subset-description cost of the general CCG-04
existence proof is avoidable in this scalar example, and the
extra classical offset can be dropped without increasing its
target quantum budget.

Across all 32 finite threshold points in the receipt
(r=2,4,8,16; N=16,64,128,256; targets 90%,99%), the resource
budgets and target attainment are checked exactly using
integer binomial counts. These are counts for the logical
communication interface, not estimates of hardware energy,
elapsed time or total gates. The table-based local circuit
can be much more expensive than direct evaluation.

## 5. Reproduction and scope

Run from this directory with Node.js 18+:

    node implementation07.js > regenerated07.json
    cmp implementation07_receipt.json regenerated07.json

The dependency-free verifier uses BigInt arithmetic. It
enumerates all words for the listed small rank/length instances
and checks 38,874 shell-rank round trips and collisions.
It checks 15,538 label round trips for a finite selection of
capacities and cyclic offsets (all labels at each selected
offset, not all possible capacities and offsets). It verifies
259,657 allowed joint offset/Fourier incidences, 1,887 weighted
count recurrences, 2,957 uniform-range prefix probabilities,
and 77 constant-dual/closed-fidelity comparisons in small
instances. The larger cases use 512 seeded rank round trips
and 2,048 seeded code round trips through rank 16 and N=256.
The seeded cases may repeat. The 32 target-budget points
use exact fidelity comparisons, including the failure of
the previous optimal integer budget and of the preceding
full shell.

The script tests integer encodings, preparation probabilities,
and the combinatorial identities used in the proof. It does
not simulate the full coherent protocol, synthesize or count
its quantum gates, audit rotation angles, or run a quantum
device. The asymptotic gate/space bounds are proved resource
upper bounds with unspecified constants.

Next: a reversible circuit compiler with actual local gate and
peak-qubit receipts; smaller-workspace ranking and preparation;
an explicit physical memory/latency contract; and formal proofs
of the algebraic and quantum layers. The general non-scalar
finite expected-cost problem and the remaining nonlattice
matrix-space minima are unchanged. No deployed cryptographic
hardness result, Shor resource reduction or BM-02 improvement
is inferred.
