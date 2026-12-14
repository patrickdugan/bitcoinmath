# CCG-16: Optimal voluntary inventory disposal and correction-barrier phase rigidity

Status: exact discrete inventory optimization, independent finite-state checks,
matched demand-trace comparisons, and exact phase-infeasibility certificates.
No new coherent circuit identity, quantum simulation, physical factory design,
hardware execution, Lean verification or independent proof review is claimed.

CCG-15 charged warm-up, startup, active production, occupied inventory and
overflow. Its selected FIFO gate schedule retained eight magic states through
a long communication wait. This stage permits priced voluntary disposal,
solves the resulting fixed-trace problem in linear time per state layer, and
tests public shifts of the final correction stage.

## 1. Disposal contract

Retain the CCG-15 model. The bank starts empty. At positive multiples of P,
choose whether the factory is active. After W consecutive active opportunities
it produces a full B-state batch at each active opportunity. Off resets warm
age. Capacity is H, with forced overflow clipped before withdrawals. Injection
ports and the fixed timestamped withdrawal trace are unchanged.

After any production opportunity (including an opportunity at which the
factory stays off), and after clipping any forced overflow, the controller
may discard an integer number of stored states before that cycle's demand.
Voluntary disposal has unit price D>=0, separate from the forced-overflow
price V>=0. Holding price M>=0 is assessed on post-withdrawal stock per cycle.
There is no salvage credit. The total objective is

    O * active opportunities + S * starts + M * occupied state-cycles
      + V * forced overflow + D * voluntary discards.

The controller knows the fixed demand schedule. There is no stochastic
arrival, production interruption, state-quality dependence on age,
physical disposal latency or extra disposal error location in this model.

For constant nonnegative M and D, the restriction of voluntary disposal to
opportunity boundaries is without loss within the following extended
contract: allow disposal after arrival/clipping and before or after any
withdrawal within the same production period. For a feasible plan, move the
period's total voluntary discard to its beginning, after clipping. There
were no arrivals between that beginning and the next period. The retained
stock still covers all withdrawals of the period, and the terminal stock
is unchanged. Earlier disposal weakly decreases holding cost and changes
neither disposal cost nor subsequent forced overflow. Repeat for every
period. Before the first opportunity stock is zero. This argument does not
include a separate pre-clipping action at a production opportunity, time
varying disposal prices, or a physical erasure cost outside the contract.

## 2. Suffix-minimum Bellman theorem

Use the CCG-15 state (x,a), stock immediately before an opportunity and
previous warm age. For action u in {0,1}, define

    a' = min(W,a+1) if u=1, else 0;
    b = B if a'=W, else 0;
    y = min(H,x+b).

Choose retained inventory v with d_j<=v<=y, where d_j is total demand
in period j. The next stock is v-d_j, and y-v states are discarded.
Let L_j be the length of the period truncated at the horizon and C_j the
CCG-15 withdrawal-time correction. The exact period holding charge is
M*(L_j*v-C_j), including zero length for a final boundary opportunity.

A direct Bellman implementation enumerates the retained stock v for every
(x,a,u), costing O(W H^2) work per period. The following factorization
removes one inventory dimension.

For fixed destination age a', group transitions by post-deposit stock y,
and let

    G(a',y) = min_{(x,a,u) leading to (a',y)}
        [D_prev(x,a)+O*u+S*[u=1 and a=0]
            +V*(x+b-y)+D*y].

For each v>=d_j compute the suffix minimum

    Q(a',v) = min_{y>=v} G(a',y).

The exact update is

    D_next(v-d_j,a') = Q(a',v)-D*v+M*(L_j*v-C_j).

Infeasible states have infinite cost. Initially stock and warm age are zero.
A nonzero demand before the first opportunity is infeasible. Minimize the
final layer over stock and warm age.

Proof. Substitute the transition cost for retaining v. Its dependence on
the predecessor and deposit is entirely inside G; the remaining terms
-D*v+M*(L_j*v-C_j) depend only on the successor and the period. The feasible
predecessor groups are exactly those indexed by y>=v. This proves the
displayed update and its equivalence to enumerating every action and
discard amount. Induction over the layers proves optimality. Keeping an
argmin predecessor and action for each suffix minimum reconstructs an
attaining plan; v is recovered from successor stock plus period demand.
The independent cyclewise ledger verifies the plan's feasibility,
conservation and objective.

For K=(H+1)(W+1), both transition grouping and all suffix minima require
O(K) time per period. Over m periods the optimization takes O(mK) time
and O(K) rolling cost storage. Checkpointing every 512 periods recovers
the activation/discard word with O(K*(ceil(m/512)+512)+m) storage,
including the output word. The separate cyclewise ledger adds O(end)
time. Safe-integer objective bounds are checked before the computation.
This is an exact fixed-demand optimizer, not a global quantum gate
scheduler.

## 3. Exact price threshold

Let C*(D) be the optimal cost at disposal price D, with all other prices
and the trace fixed. The finite feasible plan set is independent of D.
Every plan has an affine cost with a nonnegative integer slope equal to
its discarded count. Therefore C*(D) is nondecreasing, concave and
piecewise linear, bounded above by the no-disposal optimum C_nd.
The latter is feasible whenever the trace is feasible: retaining otherwise
discarded stock under identical activation is monotone through clipping
and withdrawals.

There is a useful finite threshold bound. For a plan discarding k states
over a horizon T, omit all its voluntary discards but keep the activation
decisions. The resulting inventory dominates the original. Conservation
shows that the increase in cumulative forced overflow plus additional
remaining stock equals the cumulative omitted discards. The extra occupied
area is at most k*T and the extra overflow is at most k. Its non-disposal
objective therefore increases by at most k*(M*T+V). If D>=M*T+V, omitting
the discards cannot increase cost. Thus C*(D)=C_nd for such D.

It follows that the least nonnegative integer D with C*(D)=C_nd can be
found by monotone bisection, and two adjacent integer optima suffice to
certify its exact value (if it is positive). At the threshold, discarding
and retaining may both attain the optimum. This is a threshold for strict
cost improvement, not a claim that all optimal policies stop discarding.

## 4. Matched CCG-15 trace results

Use the same rank-eight, 32-evaluation quarter-record circuit, same
batch4-small profile (B=H=16, P=4), and same critical/FIFO chronological
orders. Freeze the previous warm-up choice W=2, O=256, S=2048, M=V=1,
and four cycles of both offline and live pre-roll. Five disposal prices
are registered. The objective sums the preparation and two live banks;
the conservative noise charge retains all reserved bank slots and all
inherited gate and link locations. Therefore at unchanged timing, the
conditional fidelity floor and allocated peak remain unchanged.
The model assumes disposal does not introduce additional fault locations.

| Discard price | FIFO cost | Critical cost | FIFO occupied state-cycles | Critical occupied state-cycles | FIFO discarded | Critical discarded |
|---:|---:|---:|---:|---:|---:|---:|
| Forbidden (CCG-15) | 1091883 | 499827 | 582461 | 6999 | 0 | 0 |
| 0 | 514691 | 493715 | 8067 | 2707 | 2296 | 1320 |
| 1 | 516987 | 495035 | 8067 | 2707 | 2296 | 1320 |
| 16 | 525821 | 499801 | 16185 | 6943 | 14 | 2 |
| 128 | 527183 | 499827 | 16233 | 6999 | 12 | 0 |
| 4096 | 560227 | 499827 | 18045 | 6999 | 8 | 0 |

At price 16 the FIFO objective falls by about 51.84%, with 14 voluntary
discards and no gate retiming. Its occupied area falls by about 97.22%.
The critical-path objective decreases by only 26 units at this price.
The ratio of the two costs changes from about 2.18 to about 1.052.
The free-disposal solution can discard substantially more states; lower
holding and startup charges should not be conflated with fewer produced
states. The critical order remains faster (74409 versus 74665 cycles).
Peak allocation is 1682 versus 1683 slots and the respective conditional
squared fidelity floors are .99187253335 and .99182573755.

### Bob's exact discard-price crossover

For Bob's live bank alone at the previous FIFO timestamps, the old optimum
is 811152. At D=70552 the new optimum is 811144; at D=70553 it is 811152.
The least integer price at which the no-disposal optimum is recovered is
therefore 70553. The selected tied disposal plan still drops eight states,
and has occupied area 7328 rather than 571744.

For the matched critical order, the no-disposal optimum is 232032.
At D=4 the new optimum is 231964; at D=5 it reaches 232032. The exact
integer threshold is 5. Both endpoint optimizations were independently
replayed in audit16.js. The FIFO threshold is close to the long wait
duration of 70548 cycles, as expected from the holding penalty, but it is
derived from the full fixed-trace optimization and not asserted to equal
the length of that wait. These prices are illustrative model units.

## 5. Correction-stage phase rigidity

The final Bob correction stage's original timestamps are fixed relative
to its start. Test a public additional delay w=0,1,2,3 cycles before that
stage, after receipt of the classical message. Shift only its Bob
injections and the live end; preserve all earlier gates, local precedences
and link reservations. Alice's demand is unchanged, with an extended
horizon. The optimizer retains the previous warm pre-roll and prices
the extra idle cycles conservatively on both data registers, output and
reserved banks. The boundary is validated against the archived stage T
count. There is no measurement-conditioned delay or data-dependent
rescheduling.

All six positive shifts (three per gate order) are infeasible. This
conclusion has an independent capacity certificate. Compute the
CCG-14A backward reserve recurrence

    R_j = d_j + max(0,R_(j+1)-B).

This is a necessary stock lower bound even with immediate activation,
divisible supply and optional disposal. It is thus also necessary in the
more restrictive warm-up/full-batch model. Both matched traces give:

| Additional delay (cycles) | Required peak lower bound | Actual capacity | Result |
|---:|---:|---:|---|
| 0 | 16 | 16 | Feasible (attaining plan in receipt) |
| 1 | 20 | 16 | Infeasible |
| 2 | 24 | 16 | Infeasible |
| 3 | 27 | 16 | Infeasible |

The required peak is the maximum R_j over the shifted whole Bob trace.
The receipt records the witness period, the per-period demand maximum
and the actual capacity for every case. The positive-shift bounds do
not assert sufficiency at those larger capacities. The result proves
phase rigidity within this one-period delay grid at fixed injection
timestamps. It does not exclude waiting a full period, inserting idle
cycles within correction, changing gate order or using larger banks.
In particular no improvement is attributed to stage retiming in this
experiment. A joint scheduler would have to retime individual injections
or change the bank contract to escape these obstructions.

## 6. Verification and reproduction

Node.js 18+, no external dependencies:

    node disposal16.js > regenerated16_tests.json
    cmp disposal16_tests.json regenerated16_tests.json
    node disposal16.js --trace activation15_r8_n32_fifo.json
    node disposal16.js --trace activation15_r8_n32_quarter.json
    node audit16.js > regenerated16_summary.json
    cmp disposal16_summary.json regenerated16_summary.json

Compare the two trace command outputs as parsed JSON with the compact
disposal16_fifo.json and disposal16_critical.json receipts. The
disposal16_*_threshold.json receipts record the monotone bisection
probes. The audit independently re-solves both adjacent endpoints,
replays 30 complete bank ledgers, checks the rational fidelity decisions,
and reconstructs eight phase certificates.

The suffix optimizer is compared to an independent cyclewise DP that
enumerates every permitted discard amount. All 12288 registered
feasibility/cost comparisons pass (4736 feasible, 7552 infeasible).
There are 1097 strict improvements over the no-disposal optimum,
1261 selected policies with voluntary discards, 3552 monotone
price checks and 1184 high-price no-disposal matches. A 1025-period
checkpoint witness is also compared to the cyclewise oracle.
The 40 registered combinations of gate order, disposal price and
additional delay yield 10 feasible plans and 30 infeasible ones;
the latter are the six capacity-obstructed trace shifts repeated
over five prices. The full ledger and endpoint audit retains these
negative results.

The earlier CCG-14 coherent suite remains partial at 28/33, with
five outstanding tests due to tool timeouts. No earlier compiler or
receipt has been changed. The CCG-16 contribution is the disposal DP,
fixed-trace cost comparison and phase feasibility obstruction.
The next useful experiment is individual gate-start scheduling with
inventory and memory priced together under a finite correction
deadline. Physical disposal overhead, factory calibration, state
quality, code cycles, link physics, Lean proof and independent review
remain open. No cryptographic or Shor resource reduction follows.
