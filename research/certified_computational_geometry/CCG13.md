# CCG-13: Dependency-aware recorded routing and coherent control fanout

Status: executable logical Clifford+T circuit IR, small complex-statevector
regression, exact gate/schedule accounting, and rational conditional network
intervals. No hardware execution, fault-tolerant layout, independent proof
review, or Lean verification.

CCG-12 reduced the inverse-route T cost by retaining one toggle log per recorded
bit swap. Its fastest limited-magic schedules often recorded only half the
word swaps. This stage searches placement on the public routing dependency
graph, reduces the measured inverse's Clifford corrections, makes coherent
copies of heavily reused route controls under a scratch budget, and reorders
the emitted gate lists using a legal gate dependency graph. It keeps the
packet interface, independent heralded Fourier mask, capped retry/fallback,
and prefix/streaming Bob corrections of the preceding work.

## 1. A shorter measured inverse of a recorded Fredkin

Retain the clean-target forward gadget from CCG-12:

    CX(b,a), AND4(c,a,t), CX(t,b), CX(b,a).

Here AND4 is the exact four-T clean-target AND from CCG-11. For original
data a,b let d=a xor b and t=c d. The output data are
a'=a xor t and b'=b xor t, with the retained log t.

The previous measured inverse first restored both data bits, then erased t
by H, computational measurement m, two classically controlled CZs
CZ(c,a), CZ(c,b), and reset. The new variant preserves the parity wire
until after the correction:

    CX(b,a), CX(t,b), H(t), ML(t,m), CZL(c,a,m), XL(t,m), CX(b,a).

After the first CX, the a wire holds d=a' xor b'; after the second,
the b wire holds the original b. The log remains t=c d.
The Hadamard measurement contributes the phase (-1)^(m c d)
and amplitude 2^(-1/2). A single CZ between c and the parity wire,
conditioned on m, removes the phase. XL resets t, and the last CX
restores the original a=d xor b. Each outcome is fair and reveals no
data or reference information. This proves the inverse channel on
the recorded-swap subspace for arbitrary superpositions. It remains
valid inside the reverse route because all subsequent swaps are
undone first, the control and log are unchanged, and the middle
copy/diagonal phase does not modify either routed data coordinate.

This inverse uses one fewer conditional Clifford instruction per
recorded swap, retains the same log, and uses zero T/TD gates. It
delays final restoration of the parity wire until the feedback
correction, which can change the critical path. Both inverses remain
in the registered comparisons. At r=8,N=16, half recording makes
496 recorded bit swaps across the two parties; the new parity
inverse decreases live instructions from 29,166 to 28,670 at
exactly the same T count and width. The original-order four-start
depth changes from 2,451 to 2,429.

## 2. Public placement and fanout budgets

The stable count-driven compaction of CCG-11 is unchanged. Associate a node
with each of its public word swaps, in forward geometry order. Add an edge
from the previous use of either word; without control fanout, also add the
previous use of the same mask-control wire. Constant-controlled swaps are
included as appropriate, but only variable-controlled swaps are recordable.

Let f_i and b_i be the lengths in nodes of the longest paths ending and
starting at swap i. With D=max_i f_i, define its graph slack by

    s_i = D-(f_i+b_i-1).

This is a proxy for routing dependency, not an exact timing model for
the entire quantum protocol or its reverse. The exact emitted schedule
is assessed separately.

For lane-group size g, a per-party toggle-log cap C permits
k=min(S_v,floor(C/g)) recorded variable word swaps, with S_v the actual
number of such swaps. The compiler compares five deterministic public
placements at fixed k: first k in geometry order, last k, evenly
spaced midpoints of equal-rank bins, largest slack first, and smallest
slack first. Slack ties are resolved by the shorter outgoing tail and
then index. A recorded bit swap retains one clean log until its reverse;
lane groups reuse the log bank only after their route conjugation is
complete. For a partial final group unused logs stay zero.

All choices are made before the supplied quantum input is present.
No observed mask, arithmetic data, or measurement outcome chooses a
route or record placement. For any such placement the CCG-12 proof
applies by reversing the swaps, using their appropriate measured or
unitary inverses. The measured route's exact live T count remains

    T = T_11 - 4 R,

where R is the total recorded bit swaps and T_11 uses the same
unchanged Bob correction. The compiler checks this identity and the
log cap in each registered candidate.

### Coherent fanout

Controls are Boolean functions of the original mask. CNOT fanout into
clean ancillas produces computational-basis copies, possibly entangled
with the original mask and data. Each copy is used only as an unchanged
control. After all forward and inverse routes, including local
measurement corrections, the fanout tree is reversed before the
mask-control DAG is erased. Thus the extra copies are exactly clean
and no data are measured to choose fanout. This is an ordinary
controlled-unitary identity, not cloning of arbitrary quantum states.

Allocate a public extra control-copy budget F and limit fanMax to the
total copies of a control, including its original wire. Each control
has a demand equal to its number of route uses times the lane-group
width. Greedily give another copy to an eligible control with greatest
demand/current-copies ratio, resolving ties by wire address.
Assign copies to route uses cyclically within a group. The fanout tree
is a binary doubling schedule, and its exact adjoint clears it.
The extra allocation is at most F wires per party; it adds two CNOTs
per extra copy to that party's complete route conjugation, with no T
gates. It does not fan out the unchanged Bob correction or payload
copy controls.

The registry uses all-lane and four-lane groups, half/quarter/full/no
recording, and a fanout budget rN with at most four copies per control.
Actual allocations, rather than requested limits, are in the receipt.
The total width used for resource selection includes data, padding,
packet, mask logic, log, fanout and correction registers. The log and
fanout caps alone do not guarantee a specified total width.

## 3. Legal gate reordering

For each live stage, form a second DAG on elementary emitted instructions.
For every quantum wire, preserve the original order of all instructions
touching it. For each local measurement ML, preserve its producer edge
to every conditional CZL and XL reading that outcome. Measurements
have distinct local identifiers. Remote packet measurements are
consumed only after the stage barrier; there is no local read of them.
The CCG-10 independent preparation and reset are unchanged.

Two incomparable instructions act on disjoint quantum supports and
have no unfulfilled classical write/read dependency. They commute as
instruments, including on states entangled between those supports:
independent measurements have distinct outcome registers, and common
read-only classical controls are permitted. Therefore any topological
order of this DAG realizes the same channel. This follows by moving
each next element of a topological order left across incomparable
elements of the original order. It preserves all wire orders and
the classical dependencies just described. This justification is
restricted to this gate IR and its stage boundaries.

Compute weighted remaining path lengths in reverse topological order,
using the declared gate durations and an extra feedback delay on
local measurement-read edges. A binary max heap emits a valid order
of available instructions prioritizing the longest remaining path,
with original index as a tie-breaker. The compiler independently
checks every dependency edge in the emitted ordering. This is
a priority heuristic; its path lengths ignore competition for magic
states. It does not solve the optimal resource-constrained scheduling
problem.

Use the exact CCG-11 ASAP allocator with the stipulated shared magic
issue cap to schedule each emitted order. Preserve whichever of the
original or reordered lists has smaller live depth (original wins
ties). Both must have identical T count, instruction count, and
allocated widths. Apply the same procedure to the unchanged, strengthened
four-T direct control. All network comparisons below use these matched
schedules. The classical constraints and quantum dependencies are
unchanged by the reordering; the allocated-slot-cycle charge can
change with the scheduled depth.

## 4. Matched compiler resource sweep

The six previous size/weight points each have nineteen registered
implementations. Four are matched earlier controls: CCG-11 prefix
and stream, and CCG-12 half/full all-lane prefix. The remaining
fifteen vary inverse, placement, fanout, recording fraction and
streaming correction. The registry is finite; no optimality over
all possible circuits, placements or schedules is asserted. The
quantum/classical packet lengths and ideal retry-capped fidelity
are unchanged.

For each implementation, independently choose the better gate order
at four and sixteen shared magic starts per cycle. T and Clifford
durations are one cycle, measurements five and local feedback three.
The receipt has 114 circuit rows, 228 schedule comparisons and 684
rational interval calculations. Critical-tail reordering strictly
improves depth in 208 of the 228 schedule comparisons. The remaining
20 retain the original list. This is a count of registered model
cases, not independent hardware experiments.

### Fixed-width four-start results

The following table selects the lowest live depth among the registered
candidates with the stated per-party total width limit. The first
two depth columns are the best of the four matched earlier controls
at that limit, in their original order and after the same scheduling
optimization. This isolates the improvement from new routing choices
from the benefit of reordering the old circuits.

    r,N,w      cap    earlier original   earlier reordered   selected depth    selected choice
    8,8,6       280           873                846                 806        half-slack
    8,16,13     717         2,451              2,347               2,177        half-suffix
    16,16,13   1197         4,019              3,963               3,778        half-critical
    8,32,24    1738         6,622              6,283               5,996        half-critical
    16,32,24   2946        11,142             10,971              10,788        half-critical
    8,64,42    5909        17,751             16,892              16,710        fan-half-critical

The tie-breaking rule is lower T count, then label. Multiple placements
can have the same depth, especially when the magic supply is saturated.
These points use the previous half-record circuit's maximum party width
as the cap. In the r=8,N=16 case the new suffix placement uses 609 Alice
and 717 Bob slots, 7,436 live T gates and depth 2,177. At exactly the
same width and T count, this improves over the rescheduled old half
placement by 170 cycles (7.24%) and its original schedule by 274 cycles
(11.18%). At r=8,N=32 and cap 1,738 the corresponding T count is
22,152 and the depth improves by 287 cycles over the rescheduled
matched controls. At cap 1,684 (the CCG-11 prefix cap), the fan-quarter
candidate uses 1,422/1,684 slots, 25,224 T gates and depth 6,767,
versus 7,516 cycles for the rescheduled earlier prefix.

Across the 42 registered width/supply selections, 25 strictly improve
over the four matched earlier controls even after rescheduling those
controls; 41 improve over their original schedules. The remaining
selections retain an earlier circuit or tie its best depth. The chosen
cap lists are the previous stream, prefix, half-record and full-record
maximum-party widths, with duplicates removed. They do not exhaust
all possible integer caps.

### Higher-throughput and wider cases

At r=16,N=32 with sixteen magic starts/cycle, the original CCG-11
prefix has depth 5,660 (5,023 after reordering). With the same
per-party limit 1,940, fan-no-record achieves depth 4,060 and
unchanged 53,448 T gates. Alice uses 1,556 slots and Bob 1,940.
The extra fanout copies fit because the old peak Bob allocation
was in correction. At a larger limit 4,482, fan-half-slack
reduces depth to 3,878 with 41,288 T gates and 3,076/3,264 slots.

Without a width cap beyond the registered allocations, the four-start
minimum at this size is fan-full: depth 8,977 and 29,000 T gates,
with 4,612/4,800 slots. The rescheduled matched full-record control
has depth 10,767. The previous best original-order matched control
has depth 11,142. Extra width must be paid to use this option.
At r=8,N=64, fan-full has four-start depth 15,793 and 45,880 T gates,
requiring 6,542/6,865 slots. This is still substantially greater
local work than the direct exact oracle.

## 5. Conditional network feasibility

Use the same CCG-11 strengthened direct control, shared-factory
schedule, two-attempt independent heralded mask preparation, and
additive trace-distance error contract from CCG-10. The direct control
is itself offered the priority reordering. Every local measurement,
conditional Clifford, transmitted qubit/bit, and allocated slot-cycle
is charged under the previous stipulated rates. The classical/quantum
link startup assumptions and serial link convention are unchanged.
The rational frontier function tests both latency and fidelity
endpoint inequalities. These calculations are conditional model
certificates, not estimates for a named device or proof of physical
speedup.

The expected-online interval requires strict modeled latency advantage
and a conditional fidelity floor of at least 99% for both the packet
and direct control. q is a positive integer count of logical cycles
per transmitted qubit. At the previous half-record total-width cap
and four magic starts/cycle, the following are the depth-selected
candidates and the rescheduled matched earlier depth-selected controls:

    r,N       rescheduled earlier interval    CCG-13 interval
    8,16               [320,1605]              [299,1608]
    16,16              [126,419]               [120,421]
    8,32               [205,422]               [196,425]
    16,32              empty                   empty
    8,64               empty                   empty

For r=16,N=32 at sixteen magic starts/cycle and width cap 1,940,
the interval improves from [55,114] to [45,116] using fan-no-record.
The wider fan-half-slack configuration gives [43,110].
Those intervals are relative to the matched rescheduled direct control,
rather than the original-order direct latency. Wider or more
T-efficient schedules need not dominate the upper error-budget
endpoint. For the tested r=8,N=64 point the conditional interval
remains empty under both limited-supply contracts. No previously
negative size becomes feasible at four starts/cycle. For r=8,N=8
the selected mask cap's ideal fidelity is itself below 99%.

Of the 684 interval calculations, 373 are nonempty (160 at four
starts/cycle and 213 at sixteen). The number is not comparable to
earlier registry counts without matching the same candidates and
objectives. Gate order and placement are selected for modeled
depth, not for the largest network interval; other candidates
remain in the receipt.

## 6. Regression and bounded replay

The initial monolithic tool execution timed out. The source and
successful partial work were kept, and the exact same suite was
split into bounded invocations. All eleven receipt shards completed.
Run from this directory, with Node.js 18+ and no external dependencies:

    node compiler13.js --tests small > ccg13_tests_small.json
    node compiler13.js --tests large > ccg13_tests_large.json
    node compiler13.js --size 8 8 6 > ccg13_r8_n8.json
    node compiler13.js --size 8 16 13 > ccg13_r8_n16.json
    node compiler13.js --size 16 16 13 > ccg13_r16_n16.json
    node compiler13.js --size 8 32 24 > ccg13_r8_n32.json
    node compiler13.js --size 16 32 24 > ccg13_r16_n32.json
    for part in refs plain fan other; do
      node compiler13.js --size 8 64 42 "$part" > "ccg13_r8_n64_$part.json"
    done
    node aggregate13.js > regenerated13.json
    cmp compiler13_receipt.json regenerated13.json

For the compact archived example, parse JSON and compare the objects
rather than whitespace:

    node compiler13.js --emit 2 3 2 '{"lanes":2,"recordCap":2,"policy":"slack","fanBudget":4,"fanMax":2,"kind":"stream"}'

The default invocation runs the complete suite without shards; the
sharded path is the execution used for this handoff. The aggregate
checks all six nineteen-row groups and independently repeats the
finite width selection. It joins the small and large test cases
in default fixture order. The earlier compiler sources are unchanged.

The suite covers six parity-inverse gadget cases (including complex
reference-correlated input and both measured outcomes), 152 small
complete live-channel simulations, and 75,900 local fair-outcome
probability checks. The local histories are fixed all-zero, all-one
or alternating patterns; the 152 count includes original and
reordered circuit orders, partial/full/zero recording, fanout,
streaming and fallback. All remote packet outcomes are enumerated
for those small fixtures. The unchanged ideal mask is the supplied
Fourier input, as in CCG-11/12; preparation is not resimulated
here. Arbitrary local histories are covered by the algebraic inverse
identity and the legal topological ordering argument, not exhaustive
joint-history simulation.

Maximum observed squared-fidelity discrepancy is 1.11e-16, maximum
local measurement-probability discrepancy 1.91e-13 (rounded up),
and all tested residual workspace probabilities are zero. The
simulator uses double precision and a small cancellation threshold;
the larger measurement discrepancy remains below its 1e-10
tolerance. Gate counts, the T-saving identity, logical width and
schedule calculations are integer-valued in the tested range.
The network endpoints are calculated with exact rational arithmetic.

## 7. Remaining boundaries

The placement search and critical-tail ordering are heuristic
compilers with a finite comparison registry. A stronger next step
would search the actual gate dependency DAG and memory lifetimes
jointly, including scheduling with a finite bank of prepared magic
states, rather than an issue-rate cap alone. The width accounting
charges allocated stage registers, not optimized lifetime reuse
or a routed surface-code layout. Validated code-cycle/factory/link
parameters are still required for a physical claim. The general
nonlattice matrix communication frontier, finite expected-cost
clean fidelity, and independent Lean formalization remain open.
No new BM-02 circuit lower bound, deployed cryptographic hardness
claim, or Shor resource reduction is asserted.
