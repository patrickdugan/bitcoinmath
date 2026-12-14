# CCG-11: Stable count-driven compaction and measurement-assisted phase cleanup

Status: executable logical Clifford+T gate IR, exact Boolean routing checks,
small complex statevector regressions, and exact rational feasibility intervals
under the CCG-10 stipulated network contract. No physical hardware run,
fault-tolerant layout, independent mathematical review, or Lean verification.

CCG-10 exposed the cost of repeatedly sorting quantum data under a limited
magic-state supply. This stage replaces the comparison-driven sorter with a
stable permutation determined entirely by counts of the original mask. It also
replaces Bob's correction route with a prefix-index phase computation,
implements measurement-assisted erasure of temporary ANDs, and provides a
bounded-workspace streaming correction alternative. The same clean oracle,
mask projection, packet length, and finite retry policy are retained.

## 1. Exact temporary AND and its measured inverse

For controls a,b and a target t initially zero, use the following gate
sequence, in order:

    H(t), T(t), CX(b,t), TD(t), CX(a,t),
    T(t), CX(b,t), TD(t), H(t), SD(t).

Here TD and SD are the adjoints of T and S. The first nine gates are the
relative-phase Toffoli used in CCG-10. Between the two H gates its net
computational permutation on the target is x -> x xor a, and the phase
exponent in units of pi/4 is

    x - (x xor b) + (x xor b xor a) - (x xor a).

The exponent is zero unless a=b=1, in which case it is 4x-2.
Starting with target zero, the two H gates therefore yield |0> when
ab=0 and i|1> when ab=1. The final SD cancels the latter phase. Thus
this ten-instruction gadget is exactly

    |a,b,0> -> |a,b,ab>,

on its clean-target domain, with four T/TD gates. No assumption about
its action on a dirty target is made.

Suppose the computed ancilla is unchanged, and the two original controls
still have their original values. Apply H to t, measure it in the
computational basis, obtaining m, apply CZ(a,b) if m=1, and reset t
to zero with X if m=1. On an arbitrary joint state the branch amplitude
from the measurement is 2^(-1/2)(-1)^(m ab). The classical CZ cancels
the phase. Each outcome occurs with probability 1/2 independently of
the input, including reference correlations. This gives a T-free
measurement-assisted inverse on the specified computed-AND subspace.
It is a channel identity for all inputs in that subspace.

The compiler applies this identity only to clean-target Boolean DAG nodes.
Every node is used as an unchanged control and is erased in reverse
topological order. Linear nodes are reversed by their X/CX adjoints.
Each local measurement receives a distinct classical identifier. The
scheduler charges its duration and the feedback dependency before the
conditional CZ or X can execute. A unitary-cleanup control uses actual
adjoints instead, retaining four inverse T/TD gates per AND node.

The fair exact direct baseline is also strengthened: its clean frequency
copy is computed using this four-T gadget in place of CCG-10's seven-T
general Toffoli. In particular the improved direct control has 4rN live
T gates. This prevents attributing the clean-target improvement only
to compression.

## 2. Stable compaction without comparator history

Pad N mask positions with zeros to a power of two P. Data words for padding
are zero-initialized. Compute binary active counts for the subtrees of a
complete binary tree on the mask. The mask itself is never permuted or
measured during live execution.

For a merge of two already compacted halves of length m, let a and b be
their respective active counts. Rotate the right half cyclically right by
a mod m. Then exchange the aligned left/right positions i for every i>=a
within the two halves.

Proof of stability. The left half retains its first a active words.
For a<m, the j-th active right word, 0<=j<b, moves to position
(a+j) mod m. The nonwrapped words lie in positions at least a and are
exchanged into the left tail in order. Wrapped words occupy an initial
interval of the right half below a and are not exchanged. The combined
active prefix consequently consists of all active left words followed
by all active right words, each in its original order. The other words
may be permuted freely. At a=m, the rotation is the identity and no
exchange occurs. At a=0, exchange the entire halves. Induction gives a
stable compaction of the full array, including padding, for every mask.

To implement the conditional rotation, for each low bit k of a use a
controlled shift by 2^k, decomposed into cycles of the right-half
permutation. A shift by d=2^k uses m-d controlled word swaps.
Adding all such shifts and the m conditional tail exchanges gives
m log2(m)+1 word swaps at that merge before constant-control simplification.
For P=2^s the total is

    S(P) = P s(s-1)/4 + P - 1.

For P=16,32,64 this is respectively 63,191,543 word swaps.
By comparison the CCG-10 bitonic network has P s(s+1)/4 comparators;
each comparator additionally computes its decision from flags and
moves a flag. The new circuit retains no per-comparator history.

The count DAG uses binary full adders with carry
ab xor ((a xor b)c). The threshold controls a<=i are obtained by
decoding the low bits of a with the high count bit zero, then taking
cumulative XORs of the disjoint equality flags. All AND outputs have
clean targets. Only nodes reachable from the actual route/payload
controls are materialized. In particular Alice does not need the
root active count for copying payload, and its unused logic is pruned.

Each controlled word swap is expanded coordinatewise into Fredkin
form CX, relative-phase Toffoli, CX. This defines a monomial unitary
R with the desired classical permutation, possibly with basis-dependent
phases. Bob uses R, copies the first w active data words into the
initially zero payload, then applies the actual adjoint R-dagger.
The middle copy leaves the computed data and mask unchanged, so the
monomial phases cancel. The root active flags prevent copying inactive
padding values. Each payload bit uses an exact four-T clean-target AND.

Alice uses the same count-driven stable route on her p words, controlled
by the received mask. She applies CZ to the aligned payload coordinates
and reverses the actual route. Its intermediate permutation phases also
cancel because the middle operation is diagonal. The padded payload
positions that were inactive are zero. The result is the original
remote phase sum_i F_i p_i dot q_i, with both data registers preserved.
All logic is erased before Alice Hadamard-measures the packet. The
resulting returned classical bits have the same uniform distribution
and phase-correction contract as CCG-10.

## 3. Prefix-index correction instead of another route

The packet order is now stable, so the j-th active word corresponds
to the j-th set mask bit in original input order. Bob can correct
the measurement-induced phase directly on his unpermuted q words.
The phase from the first N returned bits is still the mask phase.

For i=0,...,N-1 and 0<=j<w let c_ij indicate that exactly j mask bits
preceding i are set, and e_ij=F_i c_ij. Start with c_00=1 and all other
indicators zero. The update is

    c_(i+1,j) = c_ij xor e_ij xor e_(i,j-1),

with the absent lower index interpreted as zero. The recurrence moves
one-hot count information forward precisely when F_i=1. Truncation
above j=w-1 is valid: on the allowed mask ball no further selected
word can occur after the count reaches w. On all valid masks,
e_ij equals one exactly when original word i is selected into payload
slot j.

For every returned classical bit m_(j,k), apply a CZ between e_ij
and q_(i,k) conditioned on m_(j,k). These are Clifford phase corrections;
they introduce no data-routing T gates. Clear the selector DAG with
the measured inverse from Section 1. Together with the mask phase,
this is the required packet correction on every branch. Bob then
applies the final Hadamards. The route-based correction is retained
as an executable comparison.

This full-prefix implementation reserves O(Nw) selector scratch slots.
A streaming alternative keeps a k=ceil(log2(w+1))-bit prefix count
and computes a row's selectors in a reusable binary decoder arena.
The decoder branches on the count bits with root F_i, retaining
only slots j<=min(i,w-1). High count bits known zero from the public
position bound may be omitted. Clear the arena before updating the
count. Increment conditioned on F_i uses clean ANDs for the carry
chain. Update high bits first, erasing each carry while its parents
still have their old values, and change the lowest bit last.
After the phase loop, reverse the sequence of increments using
controlled decrements (bitwise X conjugation of increment).
The counter returns to zero and no q word has been moved.

The reusable correction scratch is O(w+log w); the binary counter
and its carry bank are included. This saves width at the cost of
additional AND computations, serial dependencies, and local feedback.
It does not make the encoder or Alice's compaction scratch bounded
by that same expression.

For the power-of-two measured full-prefix cases counted below, the
exact live T count is

    16 r S(P) + 4 r w + 4(A_E + A_A + A_C),

where A_E,A_A,A_C count the materialized AND nodes in encoder,
Alice, and correction. There are two route conjugations, a clean
payload copy, and one forward four-T computation for each measured
AND node. With constant controls or padding this expression with
the corresponding actual route/copy counts generalizes as an upper
bound. The measured versus unitary prefix cleanup difference is
exactly 4(A_E+A_A+A_C) T gates.

## 4. Compiled resource comparisons

The packet remains N+rw qubits plus the same number of returned
classical bits. The arithmetic input interface and CCG-10
independent mask preparation are unchanged. Conditional accepted
fidelity is g=2^(-N) sum_{j<=w} binomial(N,j); for two capped attempts,
unconditional squared fidelity is (1-(1-g)^2)g+(1-g)^2 2^(-N)
for the nontrivial masks. The ideal mixture includes the zero-mask
fallback. The new correction variants realize this same channel.

Live T/TD counts (preparation separate):

    r,N,w        CCG-10 bitonic   CCG-11 route   CCG-11 prefix   streaming    direct 4T
    8,8,6              6,096           4,092          2,900       3,008          256
    8,16,13           19,928          13,208          9,420       9,804          512
    16,16,13          36,016          25,720         17,900      18,284        1,024
    16,32,24         106,368          76,556         53,448      54,496        2,048
    8,32,24           58,944          39,116         28,232      29,280        1,024
    8,64,42          163,632         109,480         80,632      83,500        2,048

The prefix circuit reduces live T counts by 49.75%-52.73% in all
six cases. At r=8,N=16 the unitary prefix variant has 10,360 T
gates, versus 9,420 with measured cleanup: exactly 940 T saved
by erasing 235 ANDs. Prefix correction replaces another route
pair, and clean payload ANDs use the cheaper decomposition.
The direct control remains much cheaper locally.

A measurement-heavy and count-controlled schedule can have greater
depth despite the reduced T count. With abundant magic supply and
unit instruction durations, at r=8,N=16 the prefix depth is 1,465
versus 1,148 for bitonic10, and at r=16,N=32 it is 4,767 versus
1,780. With four magic starts/cycle, five-cycle measurements and
three-cycle feedback, the matched bitonic/prefix live depths are:

    r,N          bitonic10      prefix        streaming
    8,16             5,025       2,710          5,035
    16,32           26,635      13,885         20,815
    8,64            40,951      21,517         39,589

The correction width (includes Bob's q,F data) at r=8,N=64
falls from 5,909 to 675 slots with streaming; the total peak Bob
width falls to 2,009 from 5,909 because the encoder now dominates.
The stream's live T count is 83,500, 3.56% above the full-prefix
variant. Its four-start depth is larger by about 84%. For
r=16,N=32 the peak Bob slots are 1,940 (prefix) versus 1,426
(streaming). The receipts preserve the measured time/width
trade-off rather than silently selecting the most favorable
version on each metric. Counts are for emitted circuits and
allocated logical slots, not minimum coherent widths.

## 5. Matched conditional network feasibility

Use the same hypothetical per-location trace-distance charges and serial
link assumptions as CCG-10 (see CCG10.md, Section 5). Every T/TD
start consumes one supplied magic state. The scheduler now also respects
local measurement-to-classical-control dependencies. Its magic-slot
allocator skips saturated issue slots with a disjoint-set lookup;
it is equivalent to finding the earliest unsaturated slot after the
wire and classical prerequisites. This is an explicit schedule, not
a claim of globally optimal scheduling. Physical factory footprint,
code distance, routing, distillation and real hardware calibration
remain outside the contract.

The integer interval requires strict latency advantage over the
strengthened exact direct control and that both schemes meet the
same 99% fidelity floor. Use K=2 capped mask attempts, 100-cycle
startup per direction, q positive integer cycles/transmitted qubit,
one cycle/returned bit, and the CCG-10 additive error rates including
reserved-slot cycles. Count every local measurement and conditional
correction location, charge feedback in depth, and reserve the whole
quantum message during serial transmission. The frontier function
uses integer and rational arithmetic for the strict latency crossing
and for the last fidelity-feasible q, checking both sides of the
endpoints. It reports online expected, online worst, and offline
live objectives for each candidate.

Selected online-expected intervals with four magic starts/cycle:

    r,N,w       bitonic10 matched     CCG-11 prefix     streaming
    8,16,13          [652,1570]         [363,1608]       [653,1595]
    16,16,13         [283,396]          [150,423]        [227,416]
    8,32,24          empty              [249,433]        empty
    16,32,24         empty              empty            empty
    8,64,42          empty              empty            empty

These are matched controls. CCG-10's previously published [639,1570]
for r=8,N=16 used a seven-T direct copy; it is now [652,1570] after
strengthening the exact control. The new prefix interval [363,1608]
is against that same four-T exact control. The newly feasible
r=8,N=32 case has no feasible matched bitonic interval under the
four-start contract.

For r=16,N=32, raising the assumed issue cap to sixteen starts/cycle
gives [72,103] for the matched bitonic circuit and [61,113] for the
prefix circuit. The r=8,N=64 case remains uncertified even at
sixteen starts/cycle (prefix requires q>=91 but its error budget
requires q<=25). At r=8,N=8,w=6 the ideal fidelity itself is below
99%, so no such target interval is expected.

There are 72 network rows (six sizes, four supply caps, three
candidate implementations), each with three objectives. The
positive interval counts are 36 for prefix, 26 for streaming, and
33 for matched bitonic10. These are parameter/objective cases,
not independent hardware experiments. With abundant supply,
some bitonic latency crossings remain lower than prefix crossings.
A throughput improvement is conditional on the local-resource,
link and fidelity contract. No general physical speedup follows.

## 6. Verification and reproducibility

From this directory, Node.js 18+ with no external dependencies:

    node compiler11.js > regenerated11.json
    cmp compiler11_receipt.json regenerated11.json
    node compiler11.js --emit 2 2 1 prefix > prefix11.json
    node compiler11.js --emit 2 3 2 stream > stream11.json

The archived compiler11_example.json and
compiler11_stream_example.json contain the compact emitted IR.
Parse JSON for comparison with the indented CLI output.
The earlier compiler08/09/10 source dependencies and receipts are
unchanged. The preparation and capped orchestration reuse CCG-10.

The regression covers 7 clean-target AND/measurement gadget
cases, 11,253 exhaustive valid-mask cases through N=10, and
640 seeded mask cases through N=64, testing stable active ordering,
root flags and prefix indices. Counts can include repeated masks
across different caps and repeated seeded cases. It runs 52
small complete live-channel simulations across the three
correction variants, including both unitary and measured cleanup,
signed complex amplitudes correlated with a reference, and
zero-mask fallback fixtures. The simulator starts from the
independently specified ideal allowed Fourier mask, rather than
resimulating unchanged CCG-10 preparation. Every remote packet
measurement outcome is enumerated. Local measurement outcomes
are fixed to zero, one or alternating patterns with the branch
probability checked before normalization; the 8,920 local
outcome checks are not exhaustive over joint local histories.
The analytic AND-inverse channel identity accounts for arbitrary
local histories independently of these finite tests.

All tests pass. Maximum observed channel fidelity discrepancy
is 1.11e-16, maximum local fair-measurement discrepancy is 6.66e-16,
and every tested residual workspace probability is zero. These
are double-precision sparse-statevector checks, not interval
certificates or formal quantum verification. Gate emissions
and finite resource schedules are counted exactly in the tested
range; the conditional network endpoint decisions are rational.
The matched legacy T counts and six limited-supply live depths
were also compared to the archived CCG-10 scenarios during
handoff verification.

## 7. Remaining work

The main bottlenecks are now the remaining two coherent data
permutations, logic allocation, and feedback latency. An improved
design can trade control fanout, count-recomputation checkpoints,
and measurement-assisted data movement under a fixed workspace
cap. The finite noise model must ultimately be replaced with
validated code-cycle/factory/link assumptions before asserting
hardware advantage. CCG-11 still treats local gates and classical
control as abstract logical operations. No EPR-assisted version,
real quantum device job, formal proof review, or reduction from
Shor or deployed elliptic-curve cryptography is claimed. BM-02
remains untouched.
