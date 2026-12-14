# CCG-08: Executable reversible circuits and the charged-link break-even

Status: executable logical-gate IR, elementary-gate emission counts and small
coherent statevector regressions. No hardware run, fault-tolerant synthesis,
Lean kernel verification, independent mathematical review or novelty audit.

This continues CCG-07's deterministic full-shell scalar protocol. We compile
the coherent preparation, compressed message, remote phase, measurement,
feed-forward and workspace erasure into explicit local gates. We also compile
a direct exact-evaluation control using the same two-laboratory interface.
The comparison is deliberately allowed to be negative.

## 1. Scope and executable interface

The inputs p_i and q_i belong to F2^r, for i=1,...,N. Alice holds all p_i,
Bob all q_i and N initially blank output bits. The desired clean isometry
preserves both inputs and writes z_i=p_i dot q_i into Bob's output.
Reference correlations are part of the correctness contract.

This implementation uses no initial shared entanglement (e=0). Local
ancillas begin in zero. It implements the deterministic full-ball variant
of CCG-07, rather than the fractional boundary-shell instrument. Fix the
maximum allowed Hamming weight w of the frequency word ell=(F_i q_i)_i,
where F_i is Bob's scalar Fourier bit. The ball has cardinality

    L=sum_{j<=w} binomial(N,j)(2^r-1)^j,
    l=ceil(log2 L).

A code of l qubits is sent Bob->Alice; after the remote phase, Alice measures
the code in the Hadamard basis and returns l classical correction bits.
For the full-ball construction the guaranteed worst-case squared fidelity is

    g_N=2^(-N) sum_{j<=w} binomial(N,j).

The resource target chooses the least w meeting the requested fidelity.
This is not necessarily the optimal fractional-shell protocol at that
integer quantum budget. The compiler has two compressed variants:
per-state constant arithmetic and selected-word variable arithmetic.

The committed compiler08.js emits an ordered local gate list with register
addresses. Its native IR contains X, CX, CCX, CZ, H, controlled RY, M
(computational measurement), and classically controlled Z/CZ. The RY
instruction stores an exact rational probability p, with the convention

    RY(2 asin sqrt(p))|0> = sqrt(1-p)|0>+sqrt(p)|1>.

For arbitrary input target states use the associated real rotation matrix.
Each controlled rotation is charged as one two-qubit logical instruction.
It is not synthesized into a discrete fault-tolerant gate set.
All multi-control Boolean tests are expanded to X, CX and CCX with clean
ancillas. Constant/variable addition, subtraction and comparison are
expanded to elementary bit operations. No QRAM, arithmetic macro, opaque
classical function or arbitrary many-qubit unitary is counted as a gate.

The four sequential stages are:

    B_prepare:       prepare the allowed Fourier word conditioned on q;
    B_encode:        compute ell, encode its rank, erase local ell;
    A_phase_erase:   decode the received rank, apply CZ against p,
                     reverse the decoder, H and measure the code;
    B_correct:       regenerate the code, apply conditional Z using
                     the returned classical bits, reverse the encoder,
                     erase ell and H-transform the Fourier output.

At the communication boundary the code register changes ownership.
Classical measurement outcomes are consumed by the correction stage.
The peak widths count allocated wire slots, including input/output
registers and scratch, not a proven minimum of necessary live qubits.

The small serialized example compiler08_example.json is the actual
selected-word gate IR at r=2, N=2, w=1. The CLI can emit either variant
for other small parameter points.

## 2. Compiling the combinatorial encoder

We use one lexicographic ordering of the complete Hamming ball instead
of first partitioning by exact shell weight. This removes a separate shell
selection/quotient step. Define the suffix count

    B(k,j)=sum_{a=0}^{min(k,j)} binomial(k,a)(2^r-1)^a

for j>=0, and B(k,j)=0 for j<0. The current budget j counts how many more
nonzero symbols may be used, including the current symbol. While scanning
a symbol from most significant bit to least, let b denote the number of
remaining bits after this bit, k the number of remaining full symbols,
and u indicate whether the earlier prefix of the current symbol is nonzero.

The number C of completions if the current bit is zero is

    C = 2^b B(k,j-1)                        if u=1,
        B(k,j)+(2^b-1)B(k,j-1)              if u=0.

If the actual bit is one, ranking adds C to the rank. At the end of the
symbol the budget decrements exactly when the symbol is nonzero. The
rank is the usual lexicographic index in the allowed ball by prefix
partition. To unrank, compare the remaining index to C: choose zero
if the index is smaller; otherwise choose one and subtract C. Induction
on the prefix length preserves the invariant that the remaining index
lies in the current prefix's completion interval. For a valid initial
code the final remainder is zero and the decoded word is unique.

The encoder restores the budget by reversing the counter updates
controlled by the unchanged word. The decoder is a reversible gate
sequence with a copied remainder; after the remote phase it is executed
backward, restoring all its scratch registers. The gates are reversible
on arbitrary bitstrings, although the lexicographic interpretation is
only asserted on valid words and codes.

### Elementary carry arithmetic

For adding two l-bit registers, the carry recurrence is the majority
of the two input bits and the incoming carry (with initial carry zero).
A majority is computed into zero by XOR of the three pairwise products,
using Toffoli gates. The subtractor uses the corresponding borrow
recurrence, with the minuend bit complemented. The compiler computes
the carries on the old word and updates its output from high bit to low
bit, erasing each carry while its lower input bits are still unchanged.
This uses a linear carry bank and leaves it clean. Constant comparisons
use the carry out of a constant addition; variable comparisons use the
final borrow and the high bit of the selected count. They uncompute
their carry banks before returning.

### Per-state and selected-word variants

The original compiler loops over each admissible budget and prefix
state. It applies a full-width constant arithmetic pass under the
corresponding equality flag. The optimized compiler selects the
public count into a zero word via explicit equality tests and CNOTs,
then performs just one variable-width addition/comparison/subtraction
per encoded bit. It clears the count by the same selection sequence.
For decoding, a separate controlled copy of the selected count permits
conditional subtraction after the decision bit has been computed.

The selected-word decoder uses l+1 bits for the count, so that
C=2^l is represented without wraparound. The rank output is modulo
2^l, which agrees with the ordinary rank on its valid domain.
The extra selected/masked words increase the reserved peak width.
This optimization reduces gate emissions in all six counted cases,
as recorded below. It is a concrete time/space trade-off rather than
a claim of optimal local arithmetic.

### Coherent preparation

For t remaining active q positions, and j used nonzero frequencies,
let C_p(t,j)=sum_{a<=w-j} binomial(t,a), with zero for an impossible
completion. On an active position the fresh Fourier bit is rotated
with probability C_p(t-1,j+1)/C_p(t,j); on an inactive position it
receives a rotation with probability 1/2. The compiler computes the
active flags and remaining/used counters with elementary gates.
It loops over the public counter states and emits the corresponding
controlled rotations, skipping zero numerator gates. The conditional
probabilities telescope to a uniform normalized projection of the
blank Fourier output onto the allowed ball. It reverses the counter
updates using q,F to erase the preparation workspace.

The subsequent local phase and Hadamard erasure are those of CCG-07.
For a pure joint input whose q probabilities are rho_q, the ideal
full-shell protocol has squared fidelity

    (sum_q rho_q sqrt(g_wt(q)))^2,

where g_t=2^(-t) sum_{j<=w} binomial(t,j). This is at least g_N, and
the all-active product test attains g_N. The compiler tests this
identity on actual gate-level statevectors, not merely on the
combinatorial count. The general correctness argument uses the
reversible rank/unrank invariant and preparation/correction identities;
the finite tests do not certify every compiled instance.

## 3. Gate-level regression and precision contract

The dependency-free test suite runs both encoding variants on every
valid word in each selected small ball, comparing the resulting code
to an independent lexicographic enumeration. It checks decoder
outputs, zero remainder, reversal, preservation of the inputs, and
zero encoder/decoder work registers. There are 498 valid word checks
across 38 encoding configurations (249 words per variant). Invalid
words are excluded from the arithmetic contract.

For six small (r,N,w) points and both compiler variants, a sparse
real-amplitude statevector simulator executes the actual emitted
gates. It tests two inputs per point: the all-active product test and
a signed coherent input with a reference register. This gives 24
full-protocol simulations, including every code-measurement branch.
It evaluates unconditional squared fidelity to the ideal clean output,
branch probabilities, total norm and residual workspace probability.
The direct exact baseline is also simulated on a reference fixture.

All 24 simulations match the predicted fidelity within 1e-10, all
reported workspace garbage probabilities are zero, and the observed
code-erasure outcomes are uniform to tolerance. For example r=2,N=2,w=1
uses l=3, has all-active fidelity 3/4 and gives 0.870512701892... on
the specified reference fixture. The exact direct baseline gives one
within rounding tolerance. These statevector checks are floating point,
not interval-certified quantum verification. The Boolean gate tests and
gate emission counts are exact integer computations.

A separate small angle experiment rounds each controlled rotation to
the nearest multiple of 2 pi / 2^s. The computed sum of |delta theta|/2
bounds its ideal operator-norm perturbation by telescoping the gates;
trace distance of the output channel is no larger than the sum when
all other operations are exact. The change in squared fidelity to any
pure target is bounded by that trace distance. The tested reference
fixture at r=2,N=2,w=1 gave:

    angle bits   simulated fidelity    computed sum bound
          8      0.870511262720        1.887393516e-3
         12      0.870512651432        3.534127282e-4
         16      0.870512701763        1.785443090e-5

The observed differences from 0.870512701892 are within those bounds.
The angle computations use double precision; the table is a numerical
check of the perturbation contract, not a certified T-count or physical
error estimate. No discrete gate synthesis was performed.

## 4. Charged resource receipts

All counts below are from streaming the fully expanded IR, not from
big-O estimates. They count gate/measurement instructions, including
the classically controlled correction slots (reserved even if an
outcome selects the identity). The simulator stores small gate lists;
the resource counter streams the gates without materializing the
largest list.

Each stage's depth is a deterministic ASAP schedule: every logical
instruction occupies one time layer and depends on the previous use
of each touched wire. Disjoint-wire instructions may share a layer.
Communication boundaries are barriers. The reported depth is the
sum of the four stage depths. It is an achievable abstract schedule,
not an optimal depth, a hardware routing result, or a time in seconds.

The direct control prepares uniform Fourier bits, computes the rN-bit
frequency copy using one Toffoli per coordinate, transmits it, applies
one CZ per coordinate, measures in the Hadamard basis, returns rN
classical bits, and uses classically controlled CZ on q,F for phase
correction. The same gate and depth convention is used. The direct
control is exact; the compressed protocols are approximate with their
specified full-ball fidelity.

    r,N    fidelity floor   qubits direct->compressed   per-state instructions  selected instructions    exact direct
    2,4      0.937500          8 ->   8                    21,170                 13,231                 48
    4,4      0.937500         16 ->  14                    72,882                 34,913                 88
    4,8      0.964844         32 ->  29                   533,307                169,593                176
    8,8      0.964844         64 ->  53                 1,949,410                478,927                336
    4,16     0.961594         64 ->  56                 3,543,705                780,755                352
    8,16     0.997910        128 -> 114                16,979,971              2,438,614                672

Classical communication equals the corresponding quantum message length
for every row. No EPR pairs are supplied. At r=8,N=16 the optimized
compiler reduces the per-state instruction count by about 6.96x, and
the scheduled depth from 14,037,278 to 1,531,366. It increases Alice's
reserved peak width from 613 to 842 and Bob's from 514 to 628.
The direct control has peak widths 256 and 272 and depth 21.

For that point the optimized instruction counts include 1,240,388
Toffolis, 574,362 CNOTs, 622,556 X gates and 822 controlled rotations.
The remaining phase, Hadamard, measurement and correction instructions
are separately recorded in the JSON receipt. The direct exact control's
total is 672. Thus the local-gate cost of this first compiled compression
is several orders of magnitude larger. No overall performance advantage
is established.

### Explicit latency and reserved-slot-time contract

For a simple abstract serial-link model, charge tau_g per local gate
layer, tau_Q per transmitted logical qubit and tau_C per returned
classical bit. Stages and transmissions do not overlap; a quantum
message and a classical reply use their link serially. This deliberately
idealizes gate durations (including rotations and measurements), ignores
routing, link startup, fault-tolerance and decoder delays, and uses
equal link startup overheads for the two protocols.

With l<rN, the compressed compiler is faster in this model precisely if

    (rN-l)(tau_Q+tau_C) > (D_cmp-D_direct) tau_g.

For the selected-word compiler at r=8,N=16 this threshold is

    (tau_Q+tau_C)/tau_g > 1531345/14 = 109381.7857...

and at r=8,N=8 it is 288706/11 = 26246.0. The row with zero saved
qubits cannot beat the direct control under this contract.
These are dimensionless break-even ratios, not estimates of actual
link or gate latency.

A second local charge sums reserved wire slots times scheduled stage
layers. In each stage the active laboratory reserves all allocated
stage wires; the inactive laboratory retains its required input/output
data (Alice retains p while Bob computes, Bob retains q,F while Alice
computes). Released workspace and the transmitted code are not charged
twice. Link transit, classical storage, and any outside references are
excluded. At r=8,N=16 the selected-word count is 1,294,832,932 reserved
slot-layers, versus 7,120 for the direct control. This is a cost of the
particular allocation and abstract schedule. It is not a lower bound on
coherent qubit-time and does not imply that the entire allocated scratch
space remains entangled during every layer.

The negative comparison survives the first optimization. It is useful
as a baseline for more efficient reversible combinatorial arithmetic,
local workspace reuse, and hardware-specific cost models.

## 5. Reproduce and inspect

From this directory, use Node.js 18 or later:

    node compiler08.js > regenerated08.json
    node compiler08.js --emit 2 2 1 > example08.json
    node compiler08.js --emit-serial 2 2 1 > example08_serial.json

The first command runs all encoder, coherent, angle and resource tests.
The receipt has exact integer counts and floating-point diagnostics.
A byte-identical replay in the same V8 environment is required by the
remote handoff; different JavaScript runtimes can differ in the last
digits of the floating-point statevector/rotation entries. The code
asserts its numerical tolerances before emitting the receipt.
The example file is a compact JSON representation of the same IR;
the CLI indents JSON for readability. Parse the two JSON objects before
comparison. The example is for the selected-word compiler only.
Gate lists for large configurations can be very large; the default
resource counter is a streaming computation.

## 6. Remaining work

The local resource counts establish that reducing link volume is
insufficient to demonstrate a speedup in the current implementation.
A future compiler should eliminate repeated wide rank computations,
reduce depth and scratch, and synthesize rotations with a concrete
discrete gate library. One possible direction is a streaming enumerative
code with reversible arithmetic and a tunable block size. A further
comparison should account for actual quantum-link bandwidth, entanglement
supply, error correction, routing and classical feedback latency.

The fractional-shell optimum of CCG-07 has not been compiled here.
There is no hardware measurement, demonstrated physical advantage,
new tensor-rank bound for BM-02, ECDLP hardness conclusion, or
resource-preserving reduction to Shor's algorithm. The general
finite expected-budget and nonlattice algebraic frontiers remain open.
