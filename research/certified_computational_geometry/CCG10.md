# CCG-10: Rotation-free Clifford+T packets, finite magic supply and network feasibility

Status: executable local discrete-gate IR, exact binary and rational checks,
small complex statevector regressions, and conditional logical resource
accounting. No physical fault-tolerance implementation, hardware experiment,
Lean proof, or independent mathematical review.

This continues CCG-09's input-independent Fourier mask and sparse packet
protocol. The goal is to remove arbitrary rotation instructions, charge
magic-state supply shared across blocks, and determine whether the previously
reported link/depth trade-off survives a stated error and memory contract.

## 1. Rotation-free mask preparation

Retain the clean scalar inner-product interface of CCG-09. Alice and Bob
hold unknown, possibly reference-entangled inputs p_i,q_i in F2^r,
i=1,...,N. The task preserves them and writes p_i dot q_i into Bob's
blank output. There are no initially shared EPR pairs in this study.

The CCG-09 full-mask ball has squared fidelity

    g = A/2^N,   A = sum_{j<=w} binomial(N,j).

The mask F must be uniform on the allowed set wt(F)<=w. Its preparation
is independent of the supplied inputs. For 0<w<N, prepare N Hadamards,
compute the acceptance bit [wt(F)<=w], uncompute the Hamming-weight
workspace, and measure only that bit. Conditioned on acceptance, F is
exactly the normalized allowed-ball state. Every Fourier amplitude has
the same positive sign. No arbitrary-angle rotation or approximate
rotation synthesis is required.

The compiler emits a binary tree of out-of-place additions to compute
the weight. Each tree node adds two child count words: a carry is XOR
of the pairwise products of the input and preceding carry bits, using
Toffoli; a sum bit is their XOR. It copies the sum into a clean register
and reverses the carry computation. The root width is sufficient for
N. A carry-out comparison against w+1 computes the predicate.
The complete count/compare prefix is reversed after writing acceptance.
Widths of all nodes at a given tree level are explicitly allocated,
rather than assuming free reuse. The w=0 and w=N endpoints prepare
zero and uniform masks deterministically.

On failure, measure and reset all mask bits to zero. Because this
occurs before any coupling to p,q, the failure outcome cannot reveal
their values or destroy their coherence. All measured bits are used
for the reset and then discarded. Repeat at most K times. If every
attempt fails, keep the zero mask and execute the same fixed-width
packet interface. This fallback gives squared fidelity 2^(-N) for
every input: it projects the ideal Fourier output onto F=0.
The deterministic endpoints do not retry.

For 0<w<N let a=g, f=1-a. For any input, including references,
the unconditional squared fidelity of the capped protocol is

    F_K = (1-f^K) a + f^K 2^(-N).

Fidelity to a fixed pure ideal state is linear in the output mixture,
and the preparation herald is independent of the input. The probability
of exhausting the preparation cap is f^K. The exact expected attempt
and reset counts are

    E[attempts] = sum_{j=0}^{K-1} f^j,
    E[resets]   = sum_{j=1}^{K} f^j.

All are recorded as reduced integer fractions. The worst reservation
allows K attempts and K resets, including a reset on final failure.
The transmitted packet is always the same length
l=N+rw for w>0, and zero at w=0; a failed preparation does not silently
remove the charged message. The simulations check both the accepted
and zero-mask branches; the unconditional mixture follows from the
independent preparation probabilities. No postselection on the supplied
arithmetic input or on the final arithmetic output is used.

## 2. Discrete gates and the paired relative-phase construction

The emitted IR consists of X, H, CX, CZ, T, T-dagger, computational
measurement and classically controlled X/Z/CZ. Classical control is
part of the circuit contract. No controlled arbitrary rotations, CCX
macros, or wide arithmetic primitives survive the discrete expansion.

The compiler uses a 7-T exact Toffoli decomposition and an optional
4-T relative-phase Toffoli. For clarity, let a,b be the control bits
and x the Fourier-conjugated target bit in the decomposition.
With T phases written as exponents of exp(i pi/4), the core of
the 7-T decomposition produces the phase exponent

    x-(x xor b)+(x xor b xor a)-(x xor a)+a+b-(a xor b).

The first four terms vanish except when a=b=1, where they equal
4x-2. The last three equal 2ab. The total is 4abx, with the target
and control bits restored. Conjugation of this CCZ by H on its target
gives the exact Toffoli. The emitted 4-T alternative has the first four
phase terms and net X^a on the target before its final H. For a=0
it is identity; for a=1,b=0 it acts as Z on the target; for a=b=1
it flips the target with a unit-modulus, target-dependent phase.
Its computational-basis permutation is precisely that of Toffoli.
Both decompositions are separately checked on all eight basis inputs.

A relative-phase permutation cannot simply replace an isolated CCX
in an arbitrary coherent circuit. We use it inside a conjugation.
If a reversible Boolean compute U is replaced by a monomial unitary

    V|x> = exp(i theta_x)|U(x)>,

then V-dagger D V equals U-dagger D U for a diagonal D in the
computed basis. The same cancellation holds for a middle operation
which uses the computed bits as controls and changes only an external
target, leaving all compute registers unchanged. On each basis branch
the phase and its conjugate cancel. This is an operator identity, so it
also holds on arbitrary superpositions and references.

The compiler uses the relative version for complete sorting prefixes
and the complete count/compare prefix, followed by their actual gate
adjoints (T interchanged with T-dagger in reverse order). The prefix
may contain other relative-phase gates internally; only its monomial
permutation matters for the outer cancellation. Copying into the packet
uses exact 7-T CCX outside this replacement. No assumption of cancellation
is made between unrelated gates or across a measurement of an unerased
history register.

### Fused phase correction

CCG-09 regenerates the entire packet to implement its returned
Hadamard-measurement correction. For a classical reply m, the phase
has exponent m_mask dot F plus the inner product of m_payload with
the sorted, masked q words.

Apply the mask phase directly to F. Sort F,q by the same reversible
network used by the encoder. For every payload position whose returned
classical bit is one, apply CZ between the sorted flag and its q bit.
Reverse the sorter. This implements the same diagonal correction without
recomputing or allocating the payload register. The route and its
adjoint may use the 4-T relative-phase version as above.

Alice still reverses her own sorting prefix before Hadamard measurement;
the outcome is uniform on the packet codes and Bob's correction is
exact on each branch. This preserves the supplied data, reference
correlations, and the intended full-ball projection. The result
is an executable discrete circuit rather than a T-count assigned
to an opaque logical Toffoli or rotation.

## 3. Discrete resource comparison

The emitted counts use the CCG-09 serial decision-control bitonic
sorter (a fanout option remains available for small IR emission).
A stage schedule is greedy ASAP on touched wires. In the basic contract
every instruction has duration one cycle and unlimited magic supply.
The table separates the live stages, after preparation, from the
input-independent preparation attempts. The exact direct control
uses the same clean oracle and exact 7-T Toffolis.

    r,N,w         qubits    live T (exact route)   live T (relative route)    direct T
    8,8,6           56           10,416                  6,096                  448
    8,16,13        120           34,328                 19,928                  896
    16,16,13       224           61,936                 36,016                1,792
    16,32,24       416          184,128                106,368                3,584
    8,32,24        224          102,144                 58,944                1,792
    8,64,42        400          284,592                163,632                3,584

At r=8,N=16,w=13, the relative implementation uses 54,856 live
instructions, depth 1,148 and 19,928 T gates, versus 83,656,
1,877 and 34,328 for its exact-Toffoli route variant. The fused
correction stage reserves 224 Bob slots rather than the 344 needed
by the packet encoder; it eliminates the regenerated 120-qubit
packet. Peak Alice/Bob slots over the live stages are 328/344.
The relative preparation attempt uses 800 T gates, 1,984
instructions and 89 slots. Its no-factory-limit unit-duration depth
is 350. The direct live control uses 2,448 instructions, depth 93
and 896 T gates. Thus the discrete compression circuit still costs
substantially more local computation. The route itself remains the
CCG-09 bitonic network; bounded-width routing is not solved here.

At K=2 the ideal unconditional fidelity of this example is
140442669368021/140737488355328 = .9979051851..., including
preparation exhaustion and fallback. Failure probability is
18769/4294967296 = .00000436999835... . The accepted-only fidelity
would be .9979095459. The resource receipt prices retries separately,
rather than treating them as free or requiring an unbounded wait.

## 4. Shared magic supply changes the crossover

The scheduler charges one supplied magic state for each T or T-dagger.
A cap J permits at most J starts per cycle across the relevant
laboratory stage, with no warmup and no cost for actually constructing
the factory. It uses explicit integer durations for Clifford, T and
measurement instructions. For local measurement/reset the classical
feedback delay is included in the reset slot duration; the preceding
measurement and reset touch the same wire. The remote classical
reply arrives before Bob's correction stage. Routing of physical
qubits, distillation protocol, code distance, factory footprint,
error correction and other physical details are not modeled.

For the parallel r=16,N=128 block plan from CCG-09, use four
32-evaluation blocks with mask caps (23,23,24,24), K=2 retries
per block. Preparation/fallback outcomes are independent across
blocks. Each conditional block's Fourier projection is independent
of the supplied inputs, so the squared fidelities multiply even
for entangled inputs spanning blocks. Their product is the exact
unconditional .9908988021448425... . It still meets the 99% target.
The packet transmits 1,632 qubits and returns 1,632 classical bits,
saving 416 of each relative to exact direct.

The parallel accounting joins disjoint block gate lists into one
schedule per stage with a single shared magic-state issue cap.
Block classical indices in this joined list remain block-local;
the joined list is used only for scheduling/resource counting,
not advertised as a standalone executable composite circuit.
Worst preparation reserves two synchronous attempts/resets
for all blocks; accepted blocks can idle. This is a conservative
reservation. All classical indices are local to their respective
blocks in execution.

Each Clifford and T instruction takes one abstract cycle, measurement
five, reset feedback three. The following link thresholds compare
scheduled local cycles; equal link startup terms cancel. Each number
is the required sum of serial per-qubit and per-bit link costs,
measured in these logical cycles.

    magic starts/cycle     compressed live depth    direct live depth    offline threshold    online worst threshold
    abundant                       1,784                    185                3.84375                6.10577
    4                            106,355                  3,687              246.79808              255.98317
    1                            425,279                 14,406              987.67548             1022.04327

The live T counts are 425,248 compressed and 14,336 direct.
The shared factory cap changes the economic conclusion by roughly
two orders of magnitude relative to abundant supply. In particular
the earlier CCG-09 single-digit abstract threshold is meaningful only
with very generous local parallel resources. No physical factory
count follows from these issue caps.

Offline preparation occurs before the supplied inputs arrive,
with the completed mask stored in a local bank. A parallel SWAP
bank into Bob's blank output adds three CX layers and 3N instructions.
The direct control can prepare its uniform mask offline too, so
the transfer latency cancels in the comparison. Offline prep is
still charged in the total work, storage, and error budget.
Online preparation keeps the supplied inputs resident during retries.
The receipt has expected and worst online reservations and offline
live latency, rather than conflating the three objectives.

## 5. Conditional network and memory contract

We next charge a hypothetical serial link and a simple conservative
error budget. This is a parameterized logical scenario, not a
calibration of a particular hardware platform.

For a packet of l qubits and l returned bits, quantum transfer takes
100+l*q cycles, classical reply 100+l*1 cycles, with q a positive
integer. The entire packet remains reserved during the quantum
transfer. Supplied data at both parties remain resident throughout
the link intervals. The scheduler uses four magic starts per cycle,
unit Clifford/T durations, five-cycle measurements and three-cycle
reset feedback. Offline mask storage is reserved for 1,000 cycles.
Worst-case allocated-slot-cycle counts include prep, local stages
and both link intervals; they may overcount live coherent memory.
They do not include a physical factory or actual error-correction
hardware.

Assume uniform per-location upper bounds on the operational
trace-distance error (equivalently a half-diamond-norm bound for
a channel, with its classical output included as appropriate).
The selected hypothetical rates are

    Clifford/control location   1e-9
    T location                  1e-8
    measurement location        1e-8
    transmitted logical qubit   1e-7
    transmitted classical bit   1e-10
    reserved slot-cycle         1e-10.

Under this additive contract the total output trace-distance error
is bounded by the capped sum of these charges. A hybrid argument
replacing one noisy location at a time uses contractivity; it
does not assume independent faults. For an adaptive capped retry
protocol, pad the reservation to its maximum branch schedule and
require the location bounds to hold uniformly on the full joint
state and classical history. Charging every reserved slot, rather
than just proven idle slots, makes the memory contribution conservative
under that stipulated per-slot bound. Squared fidelity to the pure
target decreases by no more than the total trace-distance bound.
The rates, supply cap and latency values are assumptions, not
empirical device measurements or a validated noise model. The
same charges are applied to the direct comparison.

Examples with K=2 and four magic starts/cycle:

    r,N,w          q cycles/qubit     expected latency gain     compressed fidelity floor
    8,16,13              20                -4,945.78                 .99729153
    8,16,13             300                -2,705.78                 .99597441
    8,16,13           1,000                 2,894.22                 .99268161
    16,32,24            300                 2,697.40                 .97483383
    8,64,42           1,000                71,147.06                 .92568826

Positive gain means the direct expected schedule takes more cycles.
The last two faster examples fail to certify the 99% fidelity
target under this error accounting; nominal communication savings
alone are therefore insufficient.

### Exact integer feasible intervals

The auxiliary network10_frontier.js recomputes the affine
latency, slot-cycle and additive-error functions in q using exact
integers and rational arithmetic from the charged schedules.
It checks them against all nine sampled network scenarios (18
protocol rows), then certifies the integer endpoints by testing
both sides of each strict latency crossing and the last feasible
error-budget point. No floating-point decision is used in those
endpoint certificates.

Requiring both compressed and direct protocols to meet the same
99% fidelity floor, with compressed latency strictly smaller, gives:

    r,N,w      latency objective        min q for faster   max q for packet 99%    feasible common interval
    8,16,13    online expected                 639                1570                   [639,1570]
               online worst                    687                1570                   [687,1570]
               offline live                    593                1573                   [593,1573]
    16,32,24   online expected                 272                  52                   empty
               online worst                    278                  52                   empty
               offline live                    267                  54                   empty
    8,64,42    online expected                 365                none                   empty
               online worst                    374                none                   empty
               offline live                    357                none                   empty

The r=8,N=16 positive interval is a feasibility certificate only
under this explicit contract. The two larger points have no such
certified interval, not a general impossibility result about
physical systems. Their additive upper bounds could be loose;
better memory, factory throughput, schedules or routing can
change the intersection. The exact interval audit deliberately
retains these negative cases.

## 6. Reproduction and scope

From this directory with Node.js 18+ and no external dependencies:

    node compiler10.js > regenerated10.json
    cmp compiler10_receipt.json regenerated10.json
    node compiler10.js --emit 2 2 1 > example10.json
    node network10_frontier.js > regenerated10_frontier.json
    cmp network10_frontier_receipt.json regenerated10_frontier.json

The sample compiler10_example.json is a compact JSON serialization
of the relative-phase discrete IR; compare parsed JSON for the
indented CLI output. The emitted stages specify the acceptance
attempt, failure reset, and live protocol. The retry cap and
classical branch policy described above are the orchestration
contract, not an additional monolithic compiled quantum circuit.
The optional CLI argument 'exact' emits the exact-Toffoli variant.

The receipt includes 16 computational-basis gate-identity tests
(exact and relative phase plus inverse), 3,076 exact Boolean
acceptance-predicate checks (1,291 rejecting words), 30 small
complex statevector preparation projections, 16 full discrete
channel simulations (accepted and zero-mask fallback, both
decompositions, all packet-measurement outcomes), and 12 deterministic
endpoint retry checks. It contains six discrete resource comparisons,
27 retry/supply scenarios, nine network scenarios and six shared-
supply block cases. The probability fractions and gate counts
are exact. The complex sparse statevector checks use floating
point and a small cancellation threshold. All report zero observed
residual workspace and match their target fidelities within
the stated numerical tolerances. They are not formal quantum
verification or a large-circuit simulation. The exact interval
receipt uses integer endpoints and rational fidelity arithmetic.

The previous CCG-08/09 compiler files are unchanged in this stage.
The algebraic and operational proof boundaries remain those of
the preceding CCG work. There is no result improving the BM-02
circuit threshold, no ECDLP hardness conclusion or resource-
preserving reduction to Shor, and no hardware speedup claim.

Next directions: reduce the T-heavy sorting network and replace
some reversible scratch cleanup by verified measurement-based
uncomputation; add a physically parameterized factory footprint,
code-cycle, and link-entanglement model; formalize the algebraic
interface and quantum identities. The general nonlattice minima
and finite expected-budget clean fidelity also remain open.
