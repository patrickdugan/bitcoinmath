# CCG-14A: Minimum production for fixed magic-state demand

Status: exact integer inventory theorem, independent finite-state checks, and
two replayed demand schedules from CCG-14. No hardware, new quantum algorithm,
or fault-tolerant factory implementation is claimed.

The CCG-14 resource sweep is complete (224 rows). It exposed severe nominal
overflow when both local magic-state banks keep producing during long
communication waits. Here the gate-start times and all circuit choices are
fixed. We optimize only the supply at the already authorized periodic arrival
slots. This preserves the exact demand schedule. Both the previous reserved
bank capacity and its stipulated fidelity charge remain unchanged.

## 1. Fixed-demand model

A bank starts empty at cycle zero. At positive multiples of period P there
is an opportunity to produce at most B states; bank capacity is H. The
given injection trace specifies integer withdrawals at exact cycles, each
at most the port cap J. Arrivals precede withdrawals at the same cycle.
No demand may occur before the first arrival. Excess full-batch supply
is discarded. Storage area sums post-withdrawal stock over integer
intervals [t,t+1), including no interval after the horizon.

Index the arrival opportunities by j=1,...,m and let d_j be the total
withdrawals from jP through the cycle immediately before (j+1)P,
truncated to the horizon. The final arrival at the horizon is allowed
but has no storage interval afterward. Let R_(m+1)=0 and compute

    R_j = d_j + max(0,R_(j+1)-B).

**Theorem 1.** A fixed demand trace is feasible with divisible production
if and only if R_j<=H for all j, R_1<=B, and the pre-arrival demand and
port constraints hold. It is also feasible under the same conditions
with indivisible full batches and clipping.

Necessity follows by backward induction: immediately after arrival j,
any feasible stock must cover d_j and retain enough that at most B new
states at j+1 can supply R_(j+1). Capacity and initially empty stock
give the remaining conditions. Sufficiency follows by retaining R_j
after arrival j. In the divisible model, carry stock max(0,R_(j+1)-B)
into j+1 and deposit precisely the difference to R_(j+1), at most B.
In the full-batch model, whenever current stock is smaller than R_j,
deposit B and clip to H. Otherwise skip the batch. Inductively the
preceding stock after withdrawals is at least max(0,R_j-B), so a full
batch, when needed, reaches R_j. All within-period withdrawals are
nonnegative and sum to d_j, so they are feasible at their exact
cycles. The terminal empty-demand arrival needs no supply.

## 2. Optimality

**Divisible supply.** The stated just-in-time plan has post-arrival
stock exactly R_j. The necessary lower bound R_j applies to every
feasible plan at that slot. Between arrivals, subtract the identical
withdrawals. Therefore the plan simultaneously minimizes stock at
every cycle, occupied memory area, and peak occupied inventory.
The final inventory is zero and no states spill. Production equals
total withdrawals, which is the conservation-law lower bound.

**Full indivisible batches.** The skip-unless-needed rule minimizes
the total number of active full-batch opportunities. To prove this,
take any feasible full-batch plan, and match it to the greedy plan
from the beginning. At a first disagreement both have the same
incoming stock. If greedy requires a batch, skipping it would violate
the necessary bound R_j. Hence the only possible disagreement is an
unnecessary batch in the other plan at j. Remove it. If there is a
later first skipped arrival k, move the removed batch to k. In the
intervening periods the other plan uses all full batches, and the
modified plan is feasible up to k by the reserve bound at j and
the maximal-supply continuation. Removing one batch decreases stock
by at most B, and this deficit cannot increase under later identical
clipped deposits and withdrawals. At k the inserted batch restores
at least the original stock (which is at most H); all remaining
withdrawals are feasible by monotonicity. If no later skipped slot
exists, deletion is feasible by the same reserve argument. This
exchange never increases the number of active batches. Iterate to
obtain the greedy plan. The full-batch count optimum does not assert
minimum spill, terminal stock or memory area in the indivisible
model.

The backward/forward planner is linear in the number of arrival
opportunities plus trace length, excluding the separate cyclewise
audit. No joint gate scheduling optimization is claimed. Neither
factory startup, shutdown transients, actual distillation costs nor
state-quality changes under gating are modeled.

## 3. Independent tests and matched schedules

The dependency-free inventory14.js checks all 20,000 registered
small profiles/demand words, including 4,738 feasible cases, against
an independent forward finite-state dynamic program. For every
feasible case the divisible plan has minimum occupied area and peak;
the full plan has minimum active batch count. The oracle also agrees
on infeasibility and checks eight boundary fixtures. There are 2,430
feasible full-batch cases with nonzero overflow; full-batch optimality
does not imply overflow-free supply.

The two larger examples reuse the actual chronological injection
traces from CCG-14's compiled circuits. Their saved traces and
reconstructed baseline ledgers match the earlier resource rows
exactly, including consumed T/TD, overflow, terminal stock, peak,
occupied area, live latency, allocated width and fidelity bound.
All listed state totals below sum the two live banks; the offline
preparation bank is separately included in each JSON receipt.

| Configuration | r=8,N=16, stream4 | r=8,N=32, batch4-small |
|---|---:|---:|
| Circuit | fan-full13 | fan-quarter13 |
| Quantum-link cycles per qubit | 700 | 300 |
| Live latency (cycles) | 86,496 | 74,405 |
| Live T/TD consumed | 5,388 | 25,224 |
| Always-on nominal production | 691,968 | 595,232 |
| Minimum full-batch production | 5,472 | 25,296 |
| Divisible production | 5,388 | 25,224 |
| Always-on occupied bank area | 686,572 | 2,281,025 |
| Full-batch occupied bank area | 819 | 5,446 |
| Divisible occupied bank area | 0 | 1,089 |

Under the stated timing contract the full-batch controller removes
approximately 99.21% and 95.75% of the nominal live production
opportunities, respectively. The divisible plan eliminates overflow
and final stock. The zero occupied area for stream4 means that each
required state can arrive and be consumed in the same discrete cycle;
it still needs the original peak arrival capacity and injection ports.

These are supply and storage-occupancy savings for a fixed trace,
not physical energy estimates or reductions in circuit T count.
They also do not change the CCG-14 conservative fidelity bound,
which charges the full reserved bank capacity throughout live
execution. Both qualified example schedules retain their original
99% conditional fidelity floors. Controllable batch activation with
no startup penalty is an added modeling assumption.

## 4. Reproduction

From this directory, Node.js 18+:

    node inventory14.js > regenerated_inventory14_tests.json
    cmp inventory14_tests.json regenerated_inventory14_tests.json

Regenerate either matched trace using:

    node inventory14.js --trace 8 16 13 700 fan-full13 stream4 critical
    node inventory14.js --trace 8 32 24 300 fan-quarter13 batch4-small critical

Compare parsed JSON to inventory14_r8_n16.json and inventory14_r8_n32.json.
The receipts use compact serialization. The optional trace interface
in compiler14.js leaves its original default resource results unchanged.
The fixed-trace planner and audits are independent of the quantum
statevector simulator.

The original CCG-14 aggregate retains its historical 27/33 coherent
fixtures. The supplemental case3 receipt adds one pass (28/33 total),
with 2,640 selected local outcome checks across them. Six separate
strict-reuse witness simulations passed. Larger case 4 timed out
again, including the experimental stage-local interpreter
regression14.js. No pass is claimed for cases 4-8. The 224-row
resource sweep, all 672 bank audits, and 1,472 stage audits are
complete. The earlier CCG-13 handoff was read back; its aggregate,
small coherent suite and N=8 resource shard were byte-identical.
All remaining model and physical-implementation limitations of
CCG14.md apply. No new Lean result or reduction to deployed
cryptographic problems is asserted.
