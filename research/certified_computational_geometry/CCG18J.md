# CCG-18J: Exact full-cost inventory period operators

Status: exact deterministic scalar-prefix full inventory objective, closed-form endpoint-conditioned holding, compressed Bellman recurrence with prefix minima, independent finite validation, and synthetic scaling controls. Parent: [CCG-18I](CCG18I.md), commit `d661287cff69275e31666e0a460ba5c023bdf034`. The generic bank contract is unchanged: positive-period opportunities, integer service port J, warm threshold W, full offered batches B, capacity H, priced activation/startup/overflow/disposal, nonnegative constant holding price M, and no terminal salvage. No application-specific schedule is used.

## 1. Endpoint-conditioned minimum holding

Partition the horizon into blocks [u,v), starting at each production opportunity (and a possible initial no-opportunity block). Let n=v-u. Before the block, q is cumulative service and x is stock. At an opportunity, an activation action determines the next warm age a', the offered batch and clipped stock y. Voluntary disposal retains some amount k<=y before withdrawals. At a non-opportunity, y=k=x; the warm age is unchanged.

Fix the end cumulative service p and end stock r. Conservation forces k=p-q+r. Feasible retained stock requires 0<=r and p-q+r<=y, with equality in the no-opportunity case. End service p>=q is also required. Compile E_j=min(U_j,E_(j-1)+J) starting from E_(u-1)=infinity, and q_min=max_j(L_j-J*(j-u+1)). The componentwise largest service path with the fixed endpoint is

    Q_j=min(p,q+J*(j-u+1),E_j).

It is feasible iff p>=L_(v-1), q>=q_min, E_j>=L_j for every j, and p<=min(q+J*n,E_(v-1)), in addition to the stock constraints above. Indeed, each argument of the minimum must exceed each L_j, and the endpoint constraints ensure Q_(v-1)=p. The service increments are nonnegative and at most J, because the upper envelope is nondecreasing and the propagated E increments are bounded by J. Any admissible service path with endpoint p is bounded above by this path by induction. No service shortage can occur: cumulative service never exceeds p, and initial retained stock covers p-q. Hence this path minimizes holding for fixed endpoints since M>=0 and all other within-block costs are fixed.

Define A(q,p)=sum_j(p-Q_j). Post-withdrawal stock at j is r+p-Q_j. The exact minimum holding charge is

    M*(n*r+A(q,p)).

This includes the last cycle of every block. It does not assume the globally earliest withdrawals: the terminal cumulative p is chosen by the optimizer and fixes the boundary state. Greedy service without this endpoint constraint can select the wrong paid inventory trajectory.

## 2. Fast holding evaluation

Let k index cycles 1..n. The sequence E_k is nondecreasing with increments at most J, so E_k-J*k is nonincreasing. The sequence min(q+J*k,E_k) is nondecreasing. For a fixed q,p, let h be the number of cycles before this sequence first reaches p, and let z be the number of its first h cycles where q+J*k<=E_k. Binary searches find both cuts. With S_h the prefix sum of E through h (S_0=0),

    sum_j Q_j = z*q + J*z*(z+1)/2 + S_h-S_z + (n-h)*p.

Thus after O(n) compilation, A(q,p) is computable in O(log(n+1)) and memoizable by the two cumulative endpoints. Zero port capacity and zero holding price are allowed; the formula remains exact. The implementation precomputes the propagated envelope and its prefix sums, q_min, last lower demand and the intrinsic feasibility bit. The endpoint test retains all intermediate deadlines.

## 3. Min-plus operator and stock-prefix minima

Let F_i(q,x,a) denote the optimal future full bank cost beginning at block i. At an opportunity choose on/off, update age and compute y=min(H,x+b), production charge c=O*on+S*[on and a=0]+V*(x+b-y). For admissible p and r in [0,y-(p-q)], the exact block cost plus continuation is

    c + D*(y-(p-q)-r) + M*(n*r+A(q,p)) + F_(i+1)(p,r,a').

At the initial non-opportunity segment, the only valid r is x-(p-q), and there is no production/disposal charge. The final continuation cost is zero at cumulative demand N and infinity otherwise. Minimization over the admissible choices gives the exact scalar-prefix objective by induction over blocks. Endpoint-conditioned greedy replacement leaves the next stock, cumulative service and warm age unchanged, and never increases holding.

For each destination cumulative service p and warm age a', define

    Z_i(p,a',k)=min_(0<=r<=k) [F_(i+1)(p,r,a')+(M*n-D)*r].

The coefficient can be negative; it is an algebraic rearrangement of nonnegative original charges. With k=y-(p-q), the opportunity update becomes

    c + D*k + M*A(q,p) + Z_i(p,a',k).

Compute Z by incremental prefix minima, storing the attaining r. This factors out the retained-stock dimension of each transition: after a lookup table is filled to k, every other incoming state with the same p,a' can query it in constant time. Parent choices recover the activation/disposal actions and the full capped-earliest service trace. The final witness is replayable in the original cycle contract.

For K cycles and B_op blocks, there are at most F=(N+1)(H+1)(W+1) states per boundary. Each state considers at most two activation choices and H+1 possible p, since no arrivals occur after the first cycle of the block. A direct block implementation additionally loops over r, giving O(K+B_op*F*(H+1)^2+B_op*(N+1)*(H+1)*log(P+1)) arithmetic work, excluding map overhead. The factored variant uses O(K+B_op*F*(H+1)+B_op*(N+1)*(H+1)*log(P+1)) work: the additional stock-minimum tables require at most O(F) entries per block, and each endpoint correction is cached once. These are numerical bounds; the sparse memoized implementation stores visited states, stock-minimum entries and endpoint corrections across blocks, not rolling dense layers. Optional witnesses expand back to K cycles. The optimization is for anonymous prefix-feasible demand; Hall assignment and joint task placement remain separate constraints.

## 4. Independent validation

Run `node joint18j.js > regenerated18j.json` then `cmp joint18j_receipt.json regenerated18j.json` (Node 18+, no dependencies). This session executes the source in V8; standalone Node is not invoked. The receipt contains deterministic counts.

The interval unit oracle exhausts all withdrawal sequences with fixed cumulative endpoints on nondecreasing envelopes of lengths 1..4 and values 0..3, four port caps, and all registered q,p with difference at most three. It independently minimizes the holding correction. All 18156 comparisons pass (7732 feasible, 10424 infeasible). There are 4503 feasible instances where some feasible trace has greater holding than the capped-earliest path. A complete small witness is recorded.

The full bank suite retains 1001 four-cycle window multisets and 45 profile/origin/initial-state configurations from the prior studies. An independent fixed-service-trace oracle exhausts activation and disposal histories, including overflow and final holding. It caches only full fixed trace costs within a configuration. The cycle scalar DP, direct block DP and factored block DP match all independent optima in 135135 comparisons on 45045 cases (18012 feasible, 27033 infeasible). Both block modes independently replay 36024 complete finite attaining words. The oracle visits 79893 recursion nodes and 38527 complete feasible histories for unique trace/configuration pairs. No full joint DAG search was modified or rerun in this stage.

| Mode | DP states | Main transitions | Stock-min steps | Endpoint misses | Binary steps | Compile cycles |
|---|---:|---:|---:|---:|---:|---:|
| cycle | 557533 | 1389728 | 0 | 0 | 0 | 0 |
| direct | 446603 | 1235100 | 0 | 173637 | 208557 | 180180 |
| suffix | 446603 | 675329 | 445396 | 173637 | 208557 | 180180 |

Block main transitions count candidate (p,r) pairs in direct mode and candidate p in factored mode; stock-min steps count extra table fills. Cycle transitions count candidate per-cycle service/retention actions. These are distinct operation types, and the counts alone do not prove wall-clock acceleration.

## 5. Synthetic scaling

Use the same 32 synthetic window families as CCG-18I (period 1,4,16,64; fourteen periods plus one cycle; varied capacity, warm-up, windows and ports). The full cost is compared to the original exact scalar cycle DP. All 96 objective checks pass.

| Period | Cycle transitions | Direct block transitions | Factored block transitions | Factored stock-min steps | Factored compile cycles |
|---:|---:|---:|---:|---:|---:|
| 1 | 52462 | 52462 | 11228 | 3896 | 120 |
| 4 | 132923 | 110304 | 31003 | 4626 | 456 |
| 16 | 103264 | 15519 | 5634 | 1471 | 1800 |
| 64 | 533759 | 51087 | 14414 | 2423 | 7176 |

Run `node joint18j.js --benchmark` for separate exploratory host-dependent timings, with five repetitions of eight groups of eight solves per mode, one warmup and alternating order. The source checks all summed costs. Timings are excluded from the deterministic receipt. The observed V8 results are stored separately in `joint18j_timing.json`. Each sample comprises 64 solves (eight fixtures repeated eight times); the measured section includes fresh memo tables and block compilation but excludes window generation and witness recovery. CPU model, host load and precise V8 version were unavailable.

| Period | Cycle median ms | Direct block median ms | Factored block median ms |
|---:|---:|---:|---:|
| 1 | 282 | 294 | 131 |
| 4 | 719 | 638 | 296 |
| 16 | 608 | 112 | 73 |
| 64 | 3859 | 329 | 165 |

These are exploratory host-dependent timings for the scalar-bank kernel, not end-to-end joint-search timings.

## 6. Scope

The full-cost scalar-prefix period operator is exact, including all intermediate cumulative constraints, warm-up, overflow, voluntary disposal and terminal holding. It does not solve independent-window assignment or joint precedence/width optimization. The previous generic joint search remains unchanged; integrating this operator and examining memo reuse between nearby window signatures is a next gate. All tests are generic synthetic calendars. No inherited large correction schedule, physical calibration, hardware execution, coherent simulation, Lean proof or independent human review was performed. The inherited CCG-14 coherent suite remains 28/33.
