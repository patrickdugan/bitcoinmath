# CCG-14: Finite magic inventory and clean scratch lifetimes

## Status

The registered 224-row resource sweep is complete. The audited aggregate records
27 of 33 live-channel fixtures, and the supplementary receipt
ccg14_tests_case3.json records one further pass (28/33 at this snapshot).
Six separate strict-reuse witness simulations pass. The outstanding cases
4 through 8 must not be reported as passed. This is logical modeling and small
coherent regression, without hardware execution or Lean certification.

## Resource contract

Each laboratory has an initially empty finite magic bank. At positive multiples
of period P, B states arrive, capped at H; excess arrivals are discarded. Up to
J available states are consumed by T/TD starts per cycle.

| Profile | Batch B | Period P | Capacity H | Ports J | Nominal rate |
|---|---:|---:|---:|---:|---:|
| stream4 | 4 | 1 | 4 | 4 | 4 |
| batch4-small | 16 | 4 | 16 | 16 | 4 |
| batch4-buffered | 16 | 4 | 64 | 16 | 4 |
| batch16-buffered | 64 | 4 | 128 | 64 | 16 |

The chronological scheduler preserves original shared-wire order and local
measurement-to-conditional-read edges, including feedback lag. Gate durations
are unit Clifford/T, five-cycle measurements and three additional feedback
cycles. Ready magic instructions are limited by stock and ports; compare FIFO
and longest weighted remaining DAG-path priorities. Independently audit each
dependency and each bank's cycle-wise inventory, issue counts, overflow and
occupied area. Nominal production equals consumption plus overflow plus final
stock. The necessary stage span bounds are the DAG span, ceil(t/J) and, for
t>I, P(floor(s/P)+ceil((t-I)/B))-s+1, given actual start s and initial stock I.
These are conditional lower bounds, not a global scheduling optimum.

Offline independent mask preparation uses a separate initially empty Bob bank,
two capped attempts and worst-case failure/reset reservation. Direct preparation
is deterministic. Discard its final inventory before live execution. Charge 1000
cycles of mask storage and a three-layer, 3N-CX SWAP into the blank output. The
live banks start empty and continue production during the other laboratory's
work and serialized links. For l packet qubits, quantum transfer takes 100+l*q
cycles and classical reply 100+l cycles. Reserve data and the whole in-transit
quantum packet. Only live latency is compared; offline preparation, its storage
and work are charged in the error budget. No physical factory footprint,
distillation, routing or error-correction overhead is supplied.

## Clean scratch theorem and implementation

Keep p, q, F and code reserved for their respective stages. Other wires in
these registered circuits have the clean-scratch contract of CCG-11/12/13:
initially zero, and returned to zero by the prescribed cleanup, including
conditional resets. Once a wire has had its final operation, subsequent
trace-preserving operations on other systems, including classical histories,
cannot change its unconditional marginal. Its final pure zero marginal
therefore implies a pure zero product factor immediately after that last use.
It is safe to reuse on this contract. This argument does not authorize
discarding arbitrary dead or entangled registers.

Take half-open scratch intervals [first start,last finish). Greedy interval
coloring reuses a color whose previous end is at most the new start; if
none are free, all existing colors are occupied. The number of colors equals
maximum overlap and is optimal for these fixed intervals. Independently
sweep endpoints and audit remapped physical-slot nonoverlap. The pass does not
solve joint scheduling/recomputation or assert minimal global width.

Keep three distinct area metrics: original full stage allocation, colored
pool reserved throughout each stage, and actual scratch-lifetime occupancy.
Charge reserved rather than occupied bank capacity in the fidelity bound.
The strict reuse fixture uses two clean temporary ANDs with measured inverses;
a serialized dependency-only order needs one scratch instead of two (total
width 7 to 6). Six small coherent simulations of greedy/serialized variants
pass. Greedy finite-bank width is 7, depth 40; the serialized depth 46 is a
dependency-only witness, not a separately optimized magic-inventory schedule.

## Registered results

Four sizes, seven inherited circuits (direct, CCG-11 prefix/stream, CCG-12
half, CCG-13 suffix-half/fan-quarter/fan-full), four bank profiles, two
priorities: 224 rows. Fixed (r,N,w,q) points are (8,16,13,700), (8,32,24,300),
(16,32,24,80), (8,64,42,100). They are illustrative logical costs rather
than a q sweep; periodic inventory makes the old affine-in-q interval
formula inappropriate without further analysis.

Width limits are the prior stream/prefix/half-record allocated maximum
party widths, with duplicate limits removed, plus uncapped registry search.
Now count bank reservation and offline preparation peak. Choose latency,
then colored reserved area, live T, peak, label/policy. A qualified
choice requires both schemes to fit, both conditional fidelity floors
at least .99 and strictly faster packet live latency. 21/60 overlapping
profile/width selections qualify.

Use the CCG-10 stipulated uniform trace-distance errors (Clifford 1e-9,
T 1e-8, measurement 1e-8, transmitted qubit 1e-7, returned bit 1e-10,
reserved slot-cycle 1e-10). T-location error includes magic-state quality.
Add charges for all reserved prep/live locations, storage, SWAP and links.
Subtract from exact capped ideal fidelity, clipping at zero. For nontrivial
mask g this ideal value is (1-(1-g)^2)g+(1-g)^2*2^(-N); direct is one.
These are conditional bounds under assumed uniform location errors, not
calibrated noise predictions. The aggregate independently rechecks every
fidelity numerator using integer units of 1e-10.

At r=8,N=32,q=300, prior 1684-slot cap:

| Profile | Selected packet | Live cycles | Peak | Fidelity floor |
|---|---|---:|---:|---:|
| stream4 | fan-quarter13 FIFO | 74648 | 1673 | .99201026 |
| batch4-small | fan-quarter13 critical | 74405 | 1682 | .99187286 |
| batch4-buffered | stream11 critical | 81856 | 1042 | .99102854 |

Direct latency is 77534 for stream4 and 77531 for both batched four-rate
profiles. The 64-slot bank excludes the faster registered circuits at
1684. At cap 1738 it admits fan-quarter13, peak 1730, 74372 cycles,
floor .99116000. Greater inventory does not necessarily improve a
width-constrained choice.

At r=8,N=16,q=700, cap 492, stream4 prefix qualifies at peak 489,
86965 cycles versus direct 90078, floor .99422750. The 16-slot bank
admits stream11 at 89286 cycles; the 64-slot bank admits no packet
candidate within that cap.

At r=16,N=32,q=80, no four-rate profile qualifies even uncapped.
The sixteen-rate buffered profile at cap 2946 chooses fan-quarter13:
38265 versus 41829 direct cycles, peak 2624, floor .99103252.
At the old 1940 cap no packet qualifies. At r=8,N=64,q=100 all tested
profiles/caps remain negative. The fastest uncapped sixteen-rate packet
takes 49726 versus 52059 direct cycles but its floor .98342955 fails .99.

Across the sixteen uncapped size/profile packet winners, approximately
89.8%-99.7% of nominal deposits overflow, predominantly due to long
idle/link waits and saturated banks. This is a model accounting result,
not an energy-waste estimate. A schedule-preserving controllable
production policy is a next target.

81/224 rows strictly reduce live peak party allocation by recoloring.
Maximum saving is 36 slots; maximum relative stage-width reduction
1.423%. Maximum full-timeline colored-reservation area reduction is
0.1405%; actual lifetime area can save up to 13.32% with banks still
reserved. The conservative colored reservation, not lifetime occupancy,
is used for the error budget. Existing control/log nodes remain
simultaneously live near the route middle, limiting simple recycling.

## Reproduction and limitations

Node.js 18+, no external dependencies, from this directory:

    node compiler14.js --tests small > ccg14_tests_small.json
    node compiler14.js --tests large 0 > ccg14_tests_large0.json
    node compiler14.js --case 3 > ccg14_tests_case3.json
    node compiler14.js --reuse > ccg14_reuse.json
    node compiler14.js --size 8 16 13 700 > ccg14_r8_n16.json
    node compiler14.js --size 8 32 24 300 > ccg14_r8_n32.json
    node compiler14.js --size 16 32 24 80 > ccg14_r16_n32.json
    for p in stream4 batch4-small batch4-buffered batch16-buffered; do
      node compiler14.js --size 8 64 42 100 "$p" > "ccg14_r8_n64_$p.json"
    done
    node aggregate14.js > regenerated14_summary.json
    cmp compiler14_summary.json regenerated14_summary.json

The aggregate corresponds to the original completed shards, before the
supplemental case 3. It intentionally retains the 27-case partial status.
The individual case-3 receipt adds one channel and 520 selected local
outcome checks. Example: node compiler14.js --emit 2 3 2 batch4-buffered.
Compare parsed JSON with compiler14_example.json.

The aggregate checks 224 resource rows, 672 bank audits, 1472 stage audits,
224 exact fidelity decisions, 60 selections, 3456 distinct bank fixtures
and 81 interval fixtures. Its 27 channel cases have 2120 selected local
outcome checks, all remote outcomes, zero observed garbage and maximum
fidelity discrepancy <=1.12e-16. Supplementary case 3 also passes. Six
strict-reuse witness cases pass. The coherent harness uses inherited ideal
mask states; it is not a fresh mask-preparation verification. Local histories
are selected rather than exhausted, and amplitudes use floating point.
The resource receipts are integers/rationals; the aggregate audit is not
a new execution of every schedule.

The monolithic and larger coherent runs hit tool timeouts; cases 4-8
remain outstanding at this snapshot. Run individually with --case INDEX.
No earlier compiler algorithms were changed. Prior CCG-13 aggregate,
small tests and N=8 resource receipt were replayed byte-identically from
3d21b7e9110fad2c49b33ea9b81f4971d89cc094 and the PR was updated before
this stage. Physical factory layout, routing, validated error rates, Lean
formalization and independent review remain open. No hardware speedup,
BM-02 improvement, ECDLP hardness claim or Shor resource reduction follows.
