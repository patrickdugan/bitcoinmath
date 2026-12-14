# CCG-15: Startup-aware magic production and finite schedule selection

## Status and scope

CCG-14A gave exact minimum production for a fixed injection trace without
factory startup delay or startup cost. CCG-15 introduces a warm-up state,
an activation price and occupied inventory price. It solves the resulting
fixed-trace control problem exactly and uses it inside a finite search
over inherited circuits and chronological gate priorities. The selected
circuits keep the CCG-14 scratch allocations, gate dependencies, packet
lengths and conditional fidelity contract. No new quantum circuit identity
or physical factory construction is claimed.

## 1. Discrete activation contract

An initially empty bank of capacity H has a production opportunity at
every positive multiple jP of the period P. The controller chooses
u_j in {0,1} (off/on) at each opportunity. Consecutive active opportunities
are tracked by an age a in {0,...,W}. A batch of B states arrives at the
current opportunity exactly when the new age reaches W (or remains W).
Thus W=1 is immediate production, W=2 requires one warming opportunity
before the first productive opportunity, and switching off resets the age.
Deposits clip at H, withdrawals follow arrivals at the same cycle, and
injection ports constrain the supplied demand trace. Excess supply at an
arrival is discarded. Existing stock persists during shutdown; voluntary
disposal is outside this contract.

The objective in abstract integer units is

    O * active opportunities + S * off-to-on transitions
      + M * occupied state-cycles + V * overflow states.

All four coefficients are nonnegative. Warming opportunities count as
active even when they produce nothing. No physical energy unit is assigned
to these prices. They exclude factory layout, actual distillation faults,
startup transients beyond the stipulated warm-up, and injection hardware.

## 2. Exact Bellman theorem

Let x be stock immediately before arrival j and a the previous warm age.
For the next public decision u, set

    a' = min(W,a+1) if u=1, and 0 otherwise
    b = B if a'=W, and 0 otherwise
    y = min(H,x+b)
    x' = y-d_j.

Here d_j is demand from jP through the last cycle before the next
opportunity, truncated to the trace horizon. The transition is feasible
if y>=d_j. All individual demand cycles then fit because their cumulative
withdrawals are nondecreasing and there are no intervening arrivals.
Let L_j=min(P,end-jP) and

    C_j = sum_{t in period j} demand(t)*(jP+L_j-t).

Post-withdrawal occupied area in that period is exactly L_j*y-C_j.
A withdrawal exactly at the final horizon contributes zero area.
The Bellman update is

    D_j(x',a') = min_{x,a,u leading to (x',a')}
      [D_(j-1)(x,a)+O*u+S*[a=0 and u=1]
         + M*(L_j*y-C_j)+V*(x+b-y)].

Initially D_0(0,0)=0; other states have infinite cost. Nonzero demand
before the first arrival is infeasible. Final stock and age are free
and receive no salvage credit.

Proof: The state (x,a) contains all information needed for future
feasibility and future cost under the contract. For a fixed state and
action, the new state and period cost are deterministic. Induction over
arrival opportunities therefore gives the minimum cost of reaching each
state; minimizing over terminal states gives the global minimum.
A predecessor chain reconstructs an attaining activation word. Conversely
any feasible activation word follows a path in this layered state graph.
This proves both feasibility and optimality. The independent audit
reconstructs the ledger cycle by cycle and checks demand, production,
warm-up, overflow, occupied area, conservation and the exact objective.

For K=(H+1)(W+1) and m arrival opportunities, the Bellman pass is O(mK)
time with two K-entry cost vectors. The implementation checkpoints every
512 periods. It reconstructs the path by replaying transitions within
each checkpoint block, using O(K*(ceil(m/512)+512)+m) memory including
the activation word. More generally block length b yields
O(K*(ceil(m/b)+b)+m) memory. The separate cycle-wise audit adds O(end).
The implementation uses exactly representable safe integer costs in
Float64 arrays, plus Infinity for unreachable states; it checks a
conservative safe-integer upper bound before optimization.

When W=1, S=M=V=0 and O>0, the objective reduces to CCG-14A's minimum
full-batch count. The optimal batch counts agree on all six banks of the
two matched saved schedules. With positive holding or startup costs the
old count-only policy need not minimize this objective.

## 3. Activation profiles and registered outer search

All profiles below use O=16B. Startup cost is kO; holding and overflow
prices are per state-cycle and state respectively.

| Profile | W | k | M | V |
|---|---:|---:|---:|---:|
| zero | 1 | 0 | 0 | 0 |
| cold | 1 | 8 | 1 | 1 |
| warm | 2 | 8 | 1 | 1 |
| warmHigh | 3 | 64 | 1 | 1 |

These are chosen sensitivity points, not measurements of factory prices.
For each inherited demand trace, the inner DP is run with no pre-roll
and with a full (W-1)P-cycle pre-roll (duplicates removed). Pre-roll
shifts all demand and the trace horizon by the same number of cycles.
The offline preparation bank and the two live banks are independent;
the two live banks share the same shift. This two-option registry does
not optimize all intermediate delays or allow arbitrary individual gate
retiming. The full pre-roll makes a formerly feasible always-on trace
feasible with warm-up; the no-delay option is retained where possible.

Offline preparation is priced at the inherited worst-case two-attempt
reservation (one attempt for direct). The extra pre-roll allocation is
charged conservatively using the prior offline peak, or all supplied
data plus the offline mask and both reserved bank capacities during
live pre-roll. The reserved bank error charges remain those of CCG-14;
occupied inventory is charged only in the new objective. Startup and
warm-up add no separate error-location term in this stipulated model.
All gate counts, packet lengths and inherited per-location errors are
unchanged. The error-floor decision is recomputed with exact rational
arithmetic after charging the extra reserved slot-cycles. It remains
conditional on the previous assumed uniform trace-distance bounds and
state quality, including under different activation patterns.

Two matched size/link/bank points are used:

* r=8,N=16,w=13,q=700, stream4. Direct, prefix11, suffix13, fan-full13
  with critical priority; fan-full13 also with FIFO.
* r=8,N=32,w=24,q=300, batch4-small. Direct, prefix11, fan-quarter13,
  fan-full13 with critical priority; fan-quarter13 also with FIFO.

These ten actual demand traces reproduce the CCG-14 row latency,
offline reservation, allocated width, exact fidelity and consumed
magic counts. For each weight profile, keep candidates with a certified
conditional floor >=99%. At a width cap and a deadline of
floor(pct * fastest qualified direct latency / 100), minimize activation
cost among the registered candidates. The percentages are 100,98,97,96,95.
Four width limits per size include an uncapped registry search.
Tie-break by live latency, peak, preparation time, label and priority.
The fastest direct schedule is taken from this finite registry, not an
unrestricted direct-oracle optimum. The reported Pareto set uses
activation cost, live cycles and peak slots, retaining equal-coordinate
ties. The outer search is exact only within these candidate schedules
and delay choices. It does not solve global joint gate scheduling.

## 4. Results at warm (W=2, startup price eight active slots)

Costs include both live banks and worst-reserved offline preparation.
Latencies below are live cycles only.

| r,N | Circuit | Live cycles | Peak slots | Activation cost | Conditional fidelity floor |
|---|---|---:|---:|---:|---:|
| 8,16 | direct | 90078 | 276 | 8768 | .99630584 |
| 8,16 | prefix11 | 86965 | 489 | 203493 | .99422749 |
| 8,16 | suffix13 | 86500 | 719 | 172397 | .99422425 |
| 8,16 | fan-full13 | 86496 | 1103 | 138981 | .99417122 |
| 8,32 | direct | 77535 | 560 | 18688 | .99351449 |
| 8,32 | prefix11 | 75153 | 1682 | 551854 | .99213144 |
| 8,32 | fan-quarter13 | 74409 | 1682 | 499827 | .99187253 |
| 8,32 | fan-full13 | 73469 | 2778 | 359230 | .99154837 |

All table rows use critical priority and the minimum-cost registered
pre-roll. In the N=16 case the warm compressed plans require one cycle
of offline pre-roll and no live delay. In the N=32 case the compressed
plans require four extra offline cycles and four live cycles; direct
needs four live cycles and no offline delay.

Under the warm model the direct comparator is the cheapest activation
choice whenever its latency fits. At N=16 and the 717-slot cap the
suffix route requires 719 slots once bank reservation is counted, so
prefix11 is the least-cost registered choice at the 97% deadline.
At the 1105-slot limit, fan-full13 costs 138981 and meets that deadline.
The 96% deadline is 86474 cycles; no registered plan meets it.

At N=32 and cap 1684, the quarter-record critical route fits at 1682
slots and costs 499827 while meeting the 96% deadline of 74433 cycles.
The 95% deadline (73658) is infeasible at that cap. With cap 2778,
the full-record route meets the 95% deadline, costs 359230 and has
73469 live cycles. Its lower T work reduces activation cost compared
with the more memory-constrained quarter-record route. It still costs
over 19 times the direct activation objective in these assumed units.
This makes the latency/activation/width trade-off explicit.

### The storage penalty of gate ordering

The matched N=32 quarter-record FIFO schedule is only 256 live cycles
slower than the critical schedule after the same warm-up delay.
Its optimum activation cost is 1091883 versus 499827, about 2.18x.
Total occupied bank area including prep is 582461 versus 6999.
Bob's FIFO bank retains eight states over the 70548-cycle largest
demand-free interval [3152,73700), contributing 564384 state-cycles.
The critical schedule leaves zero stock throughout its corresponding
long interval [3036,73456). These values are rechecked by idle15.js.
They describe the selected optimal activation plans. No claim that
every FIFO plan must retain precisely eight states is made.
Because stock persists through shutdown and voluntary disposal is
forbidden, discrete full-batch residuals can be expensive across a
communication wait. The next controller should price optional discard
and startup lead time jointly, and the gate scheduler should consider
bank residue at communication barriers.

## 5. Reproduction and verification

Node.js 18+, no external dependencies:

    node activation15.js > regenerated15_tests.json
    cmp activation15_tests.json regenerated15_tests.json
    node aggregate15.js 16 > regenerated15_n16.json
    cmp activation15_summary_n16.json regenerated15_n16.json
    node aggregate15.js 32 > regenerated15_n32.json
    cmp activation15_summary_n32.json regenerated15_n32.json
    node idle15.js > regenerated15_idle.json
    cmp activation15_idle.json regenerated15_idle.json

Regenerate individual trace receipts by running

    node activation15.js --trace r N w q LABEL PROFILE PRIORITY

with the ten registrations in Section 3. Compare parsed JSON to the
compact files activation15_r8_n16_*.json and activation15_r8_n32_*.json;
the file suffix full at N=16 is fan-full13, quarter at N=32 is
fan-quarter13, and fifo denotes the additional FIFO trace.

The independent exhaustive small-horizon oracle enumerates all binary
activation words in 9216 registered fixtures (3552 feasible, 5664
infeasible; 4842 of the infeasible fixtures have W>1). Every feasibility
and objective comparison passes. A separate 1025-period witness
crosses checkpoint boundaries and verifies reconstruction. The two
finite outer-search summaries independently replay 168 bank ledgers
covering 56 registered feasible delay combinations, match ten previous
resource rows, check six previous minimum-batch counts, and recompute
all rational fidelity decisions. There are 160 deadline/width/price
selections, 120 with an eligible candidate (including direct at the
100% deadline). The aggregate tool initially exceeded the tool-call
ceiling; separate N=16 and N=32 audits completed. No new statevector or
hardware run is asserted. The earlier CCG-14 coherent suite remains
28/33 with five outstanding fixtures. No Lean proof or independent
mathematical review has been run.
