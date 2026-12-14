# CCG-12: Recorded Fredkin routing with bounded toggle-log workspace

Status: executable Clifford+T circuit IR, exact logical gate counts, small
complex statevector regressions, and conditional rational network intervals.
No physical hardware execution, physical layout, fault-tolerance implementation,
Lean verification, or independent proof review.

CCG-11 replaced bitonic compaction by a stable mask-count permutation and
removed Bob's correction route through prefix-index phases. The remaining
encoder and Alice data permutations each had a forward relative-phase route
and its T-consuming adjoint. This stage develops a four-T exact controlled
swap with a one-bit coherent toggle log and a T-free measured inverse.
It retains the input interface, packet encoding, heralded Fourier mask,
retry/fallback orchestration, and prefix or streaming correction of CCG-11.

## 1. Recorded controlled swap

For computational basis control c and data bits a,b, introduce a clean
target t. Define d=a xor b and t=c d. The desired recorded swap is

    |c,a,b,0> -> |c,a xor t,b xor t,t>.

Use the exact four-T clean-target AND of CCG-11. Its forward sequence is

    CX(b,a), AND4(c,a,t), CX(t,b), CX(b,a).

The first CX places d in the existing a wire. AND4 computes t without
an unwanted relative phase. The last two CXs give b xor t and a xor t.
Thus the operation is a coherent isometry on the clean-log subspace,
including arbitrary correlations with references. The data parity
remains d, and the log is t.

For its measured inverse, first restore the data by

    CX(b,a), CX(t,b), CX(b,a).

The resulting data are the original a,b, while t remains c(a xor b).
Apply H to t and measure it, obtaining m. Apply CZ(c,a) and CZ(c,b)
conditioned on m=1, then reset t with X conditioned on m=1.
In a computational basis component the measurement contributes

    2^(-1/2) (-1)^(m c (a xor b)).

The two conditional CZs cancel this sign exactly because the exponent
is additive modulo two. Each branch has probability one-half independently
of the data and control. The reset leaves t=0. This is a T-free inverse
channel on the recorded-swap subspace. The phase identity establishes
correctness for arbitrary coherent inputs and all measurement outcomes;
it does not require measuring the control or learning the selected data.

An exact unitary inverse is also emitted for comparison by reversing the
forward gate list and taking all gate adjoints. This uses four additional
T/TD gates. The measurement variant saves these four inverse T/TD gates,
at the cost of one local fair measurement, its classical corrections,
and a retained toggle-log wire.

## 2. Route conjugation and log allocation

Retain CCG-11's stable count-driven compaction of the original mask.
The count/selector DAG is computed once per party and left unchanged
through the data movement. For each word coordinate, follow the same
public sequence of mask-controlled swaps. Some swaps use the recorded
construction above; the rest use CCG-11's relative-phase Fredkin.
All record decisions are public compile-time choices.

Bob compacts the q data, copies the active prefix into the blank packet
payload, then reverses the route in the reverse swap order. Alice
compacts her p data with the packet mask and applies the aligned CZ
phases, then reverses her route. In both cases the middle operation
leaves the routed data, count controls and logs unchanged. For the
unrecorded swaps, the relative-phase unitary is followed by its actual
adjoint. For the recorded swaps, the measured inverse is applicable
after the subsequent swaps have been undone. Therefore their
composition exactly restores the data and clears all logs, preserving
the intended copy or phase. This reasoning applies to arbitrary
superpositions and every local measurement history. Alice still erases
the packet with the existing Hadamard-measurement correction contract.

The code operates on groups of at most g bit lanes of the r-bit words.
Each group's route, middle operation and inverse are completed before
the shared log bank is reused. Bit lanes are independent data
coordinates controlled by the same unchanged mask, so partitioning them
does not change the arithmetic. They may be entangled with one another.
No decision depends on the quantum data or measurement outcomes.

For a per-party toggle-log cap C, let S_v be the number of
variable-controlled word swaps in the chosen geometry. Record the first

    k = min(S_v, floor(C/g))

such swaps in each lane group. The log bank has k g <= C wires.
If r is not divisible by g, the final group is smaller; unused log
wires remain zero. Each party records k r bit swaps over the complete
route. For the power-of-two configurations used in the main resource
sweep, the two parties have equal S_v and k. Constants or padding
can simplify controls; the compiler counts the actual variable swaps.

For a fixed correction variant, write T_11 for CCG-11's live T count.
If R is the total number of recorded bit swaps across both parties,
the emitted live count is exactly

    T_12 = T_11 - 4 R.

In the symmetric full-record case R=2 r S_v, hence the saving is
8 r S_v. This halves the T charge of the two route conjugations.
It does not halve the T cost of unchanged mask logic, payload copies,
or Bob's correction. With no records the T count matches the
corresponding CCG-11 implementation. With measured cleanup disabled,
the unitary inverse is used instead.

The toggle-log cap is an additional scratch cap, not an overall
hardware-width cap. The resource planner separately tests each
party's total allocated width. In particular, full recording over
all lanes can allocate a large log bank. With a small lane group the
log bank is smaller, but reuse introduces serial dependencies and
additional feedback latency. A large reduction in T count can
therefore coexist with increased depth.

## 3. Emitted logical resources

Each compressed candidate uses the same N+rw quantum packet and
same classical reply as CCG-11. The independent Fourier-mask
preparation and K=2 capped retry fidelity are unchanged. Counts below
exclude preparation, as in CCG-11. The baseline uses measured
full-prefix correction, and all full-record rows use that same
correction. The direct comparator retains CCG-11's four-T
clean-target payload copy.

    r,N,w      CCG-11 live T      full-record live T      reduction
    8,8,6             2,900              1,684              41.93%
    8,16,13           9,420              5,388              42.80%
    16,16,13         17,900              9,836              45.05%
    16,32,24         53,448             29,000              45.74%
    8,32,24          28,232             16,008              43.30%
    8,64,42          80,632             45,880              43.10%

The counts are identities checked against the emitted circuits,
not estimates from an asymptotic model. For r=8,N=16,w=13,
there are 63 variable word swaps per route, 504 recorded bit
swaps at each party and 4,032 saved T gates across both parties.
Compared with CCG-10's 19,928 live T count, the full-record result
is about 73% smaller. Its 5,388 T gates still exceed the
direct exact baseline's 512.

The following compares the matched four-magic-start schedules
with unit T/Clifford time, five-cycle measurement, and three-cycle
local feedback. Choose the minimum-depth circuit among the ten
registered variants per size; this is not an unconstrained global
circuit optimizer.

    r,N          CCG-11 depth     best CCG-12 depth     selected record scheme
    8,8                 921                 873          half, all lanes
    8,16              2,710               2,451          half, all lanes
    16,16             4,779               4,019          half, all lanes
    16,32            13,885              11,142          half, all lanes
    8,32              7,721               6,622          half, all lanes
    8,64             21,517              17,703          full, all lanes

All selected cases retain full-prefix Bob correction. Full recording
does not usually minimize scheduled depth: the additional measurement
and correction operations have finite latency. Under sixteen magic
starts per cycle, the CCG-11 prefix baseline has the lowest live depth
in all six tested size/cap families. The extra log storage and local
feedback can dominate once magic-state throughput is less restrictive.

### Total width caps

The planner compares the registered variants with the earlier prefix and
streaming implementations. It requires both parties' allocated live
widths to fit the stated per-party cap. For each size it considers the
previous streaming peak, previous prefix peak, and twice the latter
(with duplicate caps removed). It minimizes four-start live depth,
then live T count, among these finite candidates.

At r=8,N=16 the old prefix width cap is 492 slots and the best
candidate is the original prefix circuit. With a cap of 984 slots,
the half-record all-lane variant uses 609 Alice and 717 Bob slots,
7,436 T gates and depth 2,451. Full recording at this size uses
865/973 slots and 5,388 T gates, with slightly higher depth 2,464.
At the old streaming cap of 469, the original streaming
implementation remains the selected candidate.

At r=8,N=64 the old prefix cap is 5,909. Half-record all-lane
routing fits with peak Alice/Bob 3,854/5,909 and depth 17,751.
Full recording on all lanes requires 6,030/6,353 slots and
has depth 17,703. A fully recorded single-lane stream reduces
log-bank allocation to 543 slots per party and overall Bob peak
to 2,552, but depth rises to 77,984. The previous streaming
baseline fits within 2,009 slots and remains preferable at that
cap. These results explicitly charge the new storage and demonstrate
that the reduced T count is not a free reduction in peak width.

## 4. Conditional network feasibility

Use exactly the matched CCG-11 network contract, strengthened four-T
direct comparator, independent capped mask preparation, and stipulated
per-location trace-distance error rates. The four-start expected-online
interval requires both protocols' conditional fidelity floors to be
at least 99%, and strictly lower latency for compression. The
calculation includes local measurement/feedback, retry reservations,
serialized links and every reserved slot-cycle. It does not
include a physical factory implementation or empirical noise data.

Selected expected-online intervals (q is positive integer logical
cycles per transmitted qubit):

    r,N      CCG-11 prefix   full-record/all lanes   best-depth recorded
    8,16      [363,1608]          [332,1595]             [330,1604]
    16,16     [150,423]           [130,408]              [126,419]
    8,32      [249,433]           [216,395]              [215,418]
    16,32     empty               empty                 empty
    8,64      empty               empty                 empty

The half-record variant lowers the four-start latency crossing for the
three positive cases, with a smaller upper error-budget endpoint.
The old and new intervals need not contain each other; extra slots
and measurements can narrow the high-latency portion.
No previously negative size becomes positive at four starts
in the registered variants. The r=8,N=8 ideal fidelity is below
99% at the selected w, so it is excluded by the fidelity constraint
even before noise charges. Under higher throughput the original
CCG-11 prefix circuit can remain the better choice.
These are conditional resource trade-offs, not physical speedups.

The receipt covers six sizes, ten registered variants per size,
three scheduling contracts, and 360 rational network interval
calculations for the two limited-supply contracts and three latency
objectives. It includes the sixteen finite total-width-cap selections
and all negative intervals. No claim of optimality over every possible
log placement, group width, layout or schedule is made.

## 5. Verification

Run from this directory using Node.js 18+ with no external dependencies:

    node compiler12.js > regenerated12.json
    cmp compiler12_receipt.json regenerated12.json
    node compiler12.js --emit 2 3 2 2 2 stream > example12.json
    node compiler11.js > regenerated11.json
    cmp compiler11_receipt.json regenerated11.json

The sample is the compact serialized mixed-route circuit for
r=2,N=3,w=2, two lanes and a two-slot log cap, with streaming
correction. Parse JSON before comparing to the indented CLI output.

The test suite covers 11 recorded-Fredkin gadget cases, including
all eight classical clean-target inputs and a complex
reference-correlated state with both a diagonal phase and an external
copy, tested with both measured outcomes and a unitary inverse.
It also checks 67 small complete live-channel simulations
across full/partial/no recording, different lane groups, prefix and
stream correction, measured and unitary inverses, and two zero-mask
fallback cases. All remote packet outcomes are enumerated for those
small examples. There are 37,424 local fair-outcome probability
checks for selected all-zero, all-one or alternating histories;
joint local histories are not exhaustively enumerated. Arbitrary-history
correctness rests on the measured-inverse identity in Section 1.
The simulations use the unchanged ideal Fourier preparation as their
input, as in CCG-11, and do not resimulate preparation. Maximum
observed fidelity discrepancy is 1.11e-16, maximum local-outcome
probability discrepancy 6.66e-16, and all tested residual workspace
probabilities are zero. These are floating-point checks with a small
cancellation threshold, not formal quantum verification.

Each emitted resource configuration independently checks the exact
T-count identity and log cap. The 60 rows include both prior
correction choices and all new tested trade-offs. Integer gate
counts and rational interval endpoint decisions are exact under
the declared logical scheduling/noise contract.

The CCG-11 source is changed only to expose existing compiler
helpers and add an optional explicit compiled-program override to its
small live-channel harness. Its default behavior and previous
receipt are preserved. No earlier compiler algorithms are modified.

## 6. Next boundary

The principal remaining implementation problem is to decrease
feedback depth and log-space cost at the same time. Candidate
directions include selective recording tuned to the route DAG
rather than a contiguous prefix of variable swaps, ancilla
recomputation checkpoints, and coherent fanout of reused count
controls under explicit caps. Compare these with the current
finite registry, keeping the strengthened direct control and
retaining unfavorable results. A physical comparison still
requires validated magic factory footprint, code distance, routing,
link and logical noise parameters. No result is asserted about
deployed elliptic-curve cryptography, Shor circuit resources,
or the BM-02 circuit lower-bound threshold.
