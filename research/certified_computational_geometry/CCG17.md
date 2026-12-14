# CCG-17: Earliest scheduling for fixed magic order and correction-stage retiming

Status: exact fixed-order timing theorem, exhaustive small scheduling checks,
and finite retiming experiment on the two inherited rank-eight correction
traces. No new quantum channel simulation or physical execution is claimed.

CCG-16 found that translating every injection in the correction stage by
one, two or three cycles requires respectively 20, 24 or 27 stored magic
states, exceeding the sixteen-slot bank. CCG-17 allows individual gate
start times to change, preserving every shared-wire and classical
dependency. The experiment uses the same circuit, prefix execution,
communication interface, warm-up pre-roll and disposal price as the
matched CCG-16 comparison.

## 1. Fixed-order earliest scheduling theorem

Let G be a finite acyclic precedence graph of elementary logical gates.
Every gate has positive integer duration. Each edge i -> j imposes

    start(j) >= finish(i) + lag(i,j),  lag(i,j) >= 0.

This includes the wire order and measurement-to-feedback dependencies.
All nonmagic gates can run whenever their prerequisites permit. All
other resource constraints on them must already be encoded by the graph;
there is no additional shared Clifford throughput limit.

Each T or TD gate consumes one bank state at its start. Production is
always on, arriving in batches B at the given positive multiples of P,
clipped to capacity H before that cycle's withdrawals. At most J starts
may occur per cycle. The preceding schedule and bank history are fixed.
No voluntary discard or factory startup restriction is imposed on this
timing subproblem. Let a public total order of magic gate starts be
compatible with some feasible schedule. Starts at the same cycle are
allowed, with their order specifying only a tie-break.

**Theorem.** Execute every ready nonmagic gate at its earliest possible
cycle. At each cycle issue the longest feasible prefix of the remaining
magic order, subject to prerequisite readiness, bank stock and ports.
This gives componentwise earliest gate start times among feasible
schedules with that order. In particular its final completion time is
minimum for that fixed order.

Proof. At each arrival t, cumulative admitted supply satisfies

    A(t) = min(A(previous arrival) + B, H + D(t^-)),

where D(t^-) counts withdrawals strictly before that arrival. This is
the capacity-clipping identity, with the fixed initial history included.
Arrivals occur before withdrawals at the same cycle. Earlier withdrawals
can only increase admitted supply by induction over arrival times.

Compare the greedy execution to any feasible execution respecting the
same magic order. Induct on the index k of the magic gate. Suppose all
previous magic gates start no later in the greedy execution. Every
nonmagic predecessor of gate k can depend only on earlier magic gates;
otherwise the stipulated order could not be feasible, since gate
durations are positive. For such predecessors the earliest nonmagic
release times are no later than in the comparison execution, by
induction over their precedence paths.

Let t be the comparison start of gate k. If greedy has already started
it, the induction is complete. Otherwise, the greedy and comparison
histories both include the first k-1 withdrawals by the point where
gate k is eligible to start at t, and greedy's previous withdrawals
were earlier or equal. The admitted-supply identity implies that the
greedy stock just before that kth withdrawal is at least the comparison
stock. Among the previous k-1 injections, every one occurring at t in
greedy must also occur at t in the comparison schedule. Thus there is
no greater port usage at t in the greedy execution. The kth start is
feasible by t. The event-driven algorithm checks every relevant release,
arrival, or port-reset cycle, so it takes that start no later than t.
This proves the magic induction. All nonmagic gates, including those
following the last magic gate, then have no later starts by the ordinary
precedence induction. QED.

Incompatible orders can deadlock and are rejected. The compiler derives
orders from legal executions. Its event-driven scheduler uses readiness
heaps, a monotone magic-order cursor and the audited finite bank. The
separate ledger audit is cyclewise. Fixed-order timing optimality is not
activation-cost or width optimality. An alternative magic order or
intentional wait can improve either of those objectives.

### Period-shift bound

Suppose the stage begins with a full bank, and no intervening demands
occur before its postponed start. Any delay w in [0,P) permits replaying
the original schedule translated by P cycles: the production phase
and full starting stock are then unchanged. Hence the earliest
fixed-order finish after imposing w is no later than the original
finish plus P. This bound concerns always-on supply and the fixed
order. Warm-up/disposal feasibility must be checked separately.

## 2. Experiment and accounting

Use the CCG-16 quarter-record circuit at r=8,N=32,w=24, with the
batch4-small bank (B=H=J=16,P=4), warm-up W=2 and its existing
four-cycle preparation and live pre-roll. The original packet has
224 qubits and the final correction has 14,494 logical instructions,
including 1,964 T/TD gates and 491 measurement instructions. Both
earlier FIFO and critical prefixes are retained without change.

For each prefix, reconstruct the original correction execution and
check its completion, injection timestamps, width and reserved area
against the inherited receipt. Obtain two legal magic orders from
the original-start FIFO and critical schedulers. For each w=0,1,2,3
and each of the two priorities, either retain its fixed magic order
with earliest timing, or rerun the original adaptive chronological
scheduler. This registers sixteen correction schedules per prefix.

The graph and gate instructions remain unchanged. Every proposed
execution is audited against the original precedence edges and
the independent cyclewise supply ledger. Recompute clean-scratch
lifetimes and their interval coloring for the new starts; the
CCG-14 clean-scratch proof is required for that reuse. All phase
choices are public. No runtime arithmetic input or measurement
outcome selects the schedule.

For each distinct full injection trace, solve the CCG-16 disposal
DP at price D=16 with the previous warm-up/startup/holding/overflow
weights. The original preparation trace remains fixed. Alice's
horizon is extended or shortened to match the new live end; her
withdrawal timestamps stay fixed. Bob's prefix withdrawals stay
fixed and the correction timestamps are replaced. The production
solver includes both live banks and worst-case offline preparation.
This proves feasibility under the warm-up model, independently of
the always-on timing construction. Equal withdrawal traces share
a disposal solve but retain their schedule-specific widths and
error charges.

The conditional error charge uses the CCG-14 reserved slot-cycle
contract. Replace only the correction-stage reservation, including
the other party's persistent data and both banks, and charge any
additional delay at the barrier. The peak is the larger of the
unchanged earlier-stage/offline peaks and the new correction peak.
Gate counts, packet, ideal fidelity and all other assumed error
locations stay fixed. Check each fidelity decision with exact
integer/rational arithmetic. All reported costs are illustrative
logical units. The comparison excludes physical disposal duration,
fault locations, factory switching errors and layout.

## 3. Phase rigidity is removed by individual retiming

The following rows use the original priority's fixed magic order
on each prefix. Cycle counts include the same previous pre-roll.

| Added correction wait | CCG-16 rigid-shift lower bound | FIFO new required bank peak | FIFO finish | Critical new required bank peak | Critical finish |
|---:|---:|---:|---:|---:|---:|
| 0 | 16 | 16 | 74665 | 16 | 74409 |
| 1 | 20 | 16 | 74665 | 16 | 74409 |
| 2 | 24 | 16 | 74665 | 16 | 74409 |
| 3 | 27 | 16 | 74665 | 16 | 74409 |

The old necessary capacity certificate remains valid for the old
translated demand trace. The retimed schedules change individual
injection timestamps, hence evade that obstruction. All six formerly
excluded positive phases now have an attaining warm-up/disposal plan
with the original bank and unchanged final deadline. The fixed-order
correction span contracts by exactly the added wait in these cases:
966 to 963 cycles for FIFO, and 954 to 951 for critical.

At price 16 the original-priority cost does not improve by adding
the wait. For FIFO it is 525821, 525837, 525853, 525885 across the four
phases; for critical it is 499801, 499817, 499833, 499865.
The ability to retime is a new feasibility result rather than a
large objective improvement.

## 4. Finite cost/deadline/width comparison

At each inherited prefix, select within the sixteen registered
schedules at the original total-width cap and deadline. Also
record deadline relaxations of four and 32 cycles, with and without
positive barrier waits. Minimize disposal-inclusive activation cost,
then latency, width and schedule identifier. Both prefix experiments
select a critical correction starting without extra wait.

| Prefix and correction | Live cycles | Peak slots | Cost at D=16 | Occupied state-cycles | Discarded states |
|---|---:|---:|---:|---:|---:|
| FIFO, original FIFO | 74665 | 1683 | 525821 | 16185 | 14 |
| FIFO, critical correction | 74653 | 1682 | 524734 | 15974 | 10 |
| Critical, original critical | 74409 | 1682 | 499801 | 6943 | 2 |

Switching just the FIFO correction order reduces the matched cost
by 1087 and latency by twelve cycles. This comparison starts from
CCG-16's disposal-enabled cost, not the much larger no-disposal
CCG-15 baseline. On the critical prefix the old correction order
already wins the tested registry. All 32 schedules attain the
conditional 99% fidelity floor; some exceed the original width
cap or deadline. At the original deadline and cap, permitting the
four start phases yields 15 eligible schedule rows for FIFO and
seven for critical. Fixed and adaptive scheduling coincide on
many traces, so the DP solves only 20 distinct full demand traces.

These results leave unrestricted joint optimization of magic
order, individual gate timing, memory allocation and activation
cost open. The next useful target is a schedule search that explicitly
prices future injection residue and clean-ancilla occupancy rather
than selecting timing priority before the production optimization.

## 5. Verification and reproduction

From this directory with Node.js 18+, no external dependencies:

    node retime17.js > regenerated17_tests.json
    cmp retime17_tests.json regenerated17_tests.json
    node retime17.js --trace activation15_r8_n32_fifo.json 16
    node retime17.js --trace activation15_r8_n32_quarter.json 16

Compare the last two outputs as parsed JSON with retime17_fifo.json
and retime17_critical.json, which use compact serialization.

The independent tiny oracle enumerates magic starts for four-node
topologically indexed precedence graphs, with the fixed magic order
given by vertex index. It computes nonmagic starts by the precedence
recurrence, independently checks supply cycle by cycle and compares
the minimum completion time with the new greedy scheduler.
The 1920 registered fixtures cover all 64 DAG edge masks, five magic
masks, three bank profiles and two stage start phases. All comparisons
and 1920 whole-period translation checks pass. The oracle visits
16946 recursion nodes. These are bounded exact checks, not proof of
global scheduling optimality. The theorem supplies the general
fixed-order argument.

The two larger receipts include 32 registered schedules, 24
positive-delay rows, 20 unique demand traces, 30 disposal-DP solves
(including the shared preparation and Alice horizon solves), and 12
deadline/width selections. All dependency, supply, scratch-allocation
and exact conditional-fidelity checks pass. The original compiler14
source gains only helper exports; its existing algorithms and default
receipt schema remain intact.

No new coherent simulation, hardware run, physical factory model,
Lean proof, or independent mathematical review was performed.
The inherited CCG-14 coherent regression remains partial at 28/33,
with five cases outstanding due to execution limits.
