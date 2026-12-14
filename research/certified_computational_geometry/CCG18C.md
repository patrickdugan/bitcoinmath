# CCG-18C: Window-envelope lower bounds and certified best-first calendar search

Status: generic deterministic finite-horizon scheduling theorem, exact search, and exhaustive synthetic validation. Parent: [CCG-18B](CCG18B.md), commit `f34aea726459080da665a5b3f0842de7437e173c`. All assumptions retain the abstract CCG-18A calendar contract: fixed terminal horizon, integral deterministic tasks, topologically indexed precedence DAG with nonnegative lags, binary demand at task start, periodic finite inventory with warm-up and priced activation/holding/overflow/disposal, and nonnegative weighted reserved intervals between a producer and a reachable consumer (including a task's own duration). No inherited correction trace is used.

## 1. Precedence windows and interval lower bound

At a reachable state at the beginning of t, propagate earliest starts e_i for unstarted tasks in topological order. A running predecessor finishes at t plus its remaining duration. A completed predecessor's capped age provides all its lag-readiness tests; since the cap is at least the maximum edge lag, its represented finish may be used when taking the maximum with t. Compute latest starts l_i backwards from T-d_i using l_i <= l_j-d_i-lag(i,j) on outgoing edges. Every feasible continuation starts each unstarted task in [e_i,l_i]. An empty window proves infeasibility.

Let f_j be earliest finish, and let p_ij be the longest path from producer i to consumer j using edge weight d_i+lag(i,j), with p_ii=0. For each interval (i,j,w), the following is a lower bound on its remaining duration:

* Consumer already completed: zero.
* Producer already started, consumer unfinished: max(0,f_j-t).
* Producer unstarted: max(p_ij+d_j, f_j-l_i).

The last formula follows from the precedence path and the latest permitted producer start. The producer and consumer are both unstarted in this case. Sum these lower durations weighted by w to get A. This bounds remaining reserved slot-cycles from below. Also, each interval is compulsory on cycles u>=t where the producer must already have started (u>=l_i, or producer already started at t) and u<f_j. If compulsory weights exceed the slot cap at any cycle, or A exceeds cap*(T-t), the state is infeasible. These are necessary tests; correlated intervals can still violate the cap.

## 2. Relaxed bank problem

For every cycle u in [t,T), let L_u count unstarted demanded tasks with l_i<=u and U_u count those with e_i<=u. Write Q_u for the cumulative future withdrawals through u. Every feasible continuation satisfies

    L_u <= Q_u <= U_u,  0 <= Q_u-Q_(u-1) <= J.

At the horizon Q_(T-1) must equal the total number of unstarted demanded tasks N. Relax the task starts to anonymous integer withdrawals satisfying these constraints. Keep the exact bank dynamics, including warm age, inventory capacity, activation, overflow before voluntary disposal, withdrawal ports, and all bank prices. Let R be the optimal remaining bank cost in this relaxed problem. A finite calendar DP computes R with state (u,Q_(u-1),x,a); enumerate the feasible activation/disposal actions and withdrawal count and accumulate the original bank costs. The state count per layer is at most (N+1)(H+1)(W+1). For a fixed state/window signature the recurrence has at most 2(H+1)(J+1) outgoing action/withdrawal combinations per opportunity. Caching by time and the two envelope arrays shares bank DP work for matching window signatures.

**Admissibility theorem.** The remaining joint cost is bounded below by

    h(t,z,x,a) = lambda*A + R.

Proof: take any feasible joint continuation. Its induced withdrawals satisfy the envelope, so its bank word is feasible in the relaxation and costs at least R. Its actual remaining reserved area is at least A. Bank and area prices are separate additive terms in the objective, and lambda is nonnegative. Summation proves the bound. If R is infinite, no feasible joint continuation exists. QED.

For a cheaper control let b=ceil(max(0,N-x)/B). At least b production batches are necessary by inventory conservation; if b>0 at least b+max(0,W-1-a) active opportunities are required, including warm-up. If the state is cold and b>0, at least one startup is necessary. This gives a simple counting lower bound with the same interval term. If active opportunities required exceed the number remaining, the state is infeasible. The envelope optimum cannot be weaker than this counting bound, because it retains the same bank rules and terminal withdrawal count.

The prefix constraints do not guarantee actual window assignments. Windows [1,3] and [2,2] with anonymous withdrawals (1,0,1) at cycles (1,2,3) satisfy every prefix inequality, yet the second task cannot be assigned. The receipt includes this exact witness. The relaxation also ignores correlations between task precedence, reserved width, and withdrawals. These omissions can make the lower bound strict.

## 3. Global certificates

Search the exact CCG-18A calendar transitions, with queue key f=g+h, where g is the cost paid so far. Maintain a feasible terminal incumbent of cost U (infinity until one exists). Identical calendar states can retain the cheapest paid cost. A strictly cheaper arrival at a previously expanded state may reopen it; consistency of h is not required.

Use the CCG-18B progress/inventory/warm-age dominance certificate only among live labels at the same time and with the same started set. A rejected label can be replaced by a currently live witness of weakly smaller attainable total cost; a removed witness may itself be replaced later. Exact closed-state filtering uses only costs of previously expanded labels, and dominance-removed labels are not added to the closed set. The queue keeps a live flag to ignore stale heap entries.

**Certificate theorem.** After every completed expansion, with min(empty)=infinity,

    L = min(U, min_live f) <= C* <= U.

Proof: follow an optimal completion through exact transitions. Expansion either preserves an equivalent continuation in a successor, improves the incumbent, or discards a label by an admissible bound or replacement certificate. A bound discard has f>=U, so cannot lose a better completion. Identical-state and dominance replacements preserve a continuation of no greater total cost, even if their own f differs. An already expanded identical state has already generated its successors at weakly lower cost. Replacement/expansion preserves some represented continuation of cost <= C* unless the incumbent has already attained C*. Consequently, while a better completion remains, some live label has f<=C*. The upper bound follows from the independent replayable incumbent. QED. If no live label can improve U, return the exact optimum (including certified infeasibility if U is infinite and the queue is exhausted). A stopped run can return its current interval, distinguishing infinite bounds from a missing incumbent.

## 4. Verification

Run `node joint18c.js > regenerated18c.json` and `cmp joint18c_receipt.json regenerated18c.json` (Node 18+, no dependencies). This session executed the code in V8; standalone Node was not invoked. The independent oracle enumerates absolute start vectors and exhaustive fixed-demand factory histories; it does not use precedence windows, the relaxed DP, the dominance rules, or the best-first queue. The grid reuses all 1024 three-task CCG-18A fixtures and adds 48 four-task fixtures (four DAGs, three demand masks, two bank contracts, two capacity caps). All 1072 fixtures (766 feasible, 306 infeasible) are compared in four search modes. All 4288 optimum/feasibility comparisons pass, along with 17757 lower/upper snapshots checked against the independent optimum, and 3280 independent incumbent replays. Snapshots are taken initially, after 1, 4, 16, 64, or 256 expansions when reached, and at termination. A finite incumbent appears in 3330 snapshots, including final snapshots. All comparisons use integer costs.

| Mode | Expanded | Generated | Peak live queue | Dominance removed | Dominance rejected |
|---|---:|---:|---:|---:|---:|
| uniform | 75093 | 392055 | 191 | 0 | 0 |
| geometry_count | 7851 | 35861 | 87 | 0 | 0 |
| envelope | 5652 | 26183 | 80 | 0 | 0 |
| envelope_dominance | 5652 | 26183 | 80 | 41 | 0 |

Counting and envelope modes also record heuristic and relaxation work; dominance scans are counted. The initial envelope improves on the initial counting bound in 476 fixtures. It is exact and finite in 653, finite and strict in 299, and infinite in 120. A finite strict envelope bound may occur on an infeasible original fixture. The ordering of relaxed versus counting bounds is checked on 34258 cache-miss evaluations, including initial states. Frontier peaks are maximum simultaneously live labels, excluding stale heap entries. These are search-work counts, not measured wall-clock speedups or memory bytes. Selected complete witness records and intermediate certificate intervals appear in the receipt.

## 5. Scope

This is an exact generic finite-calendar search with a relaxation certificate. It remains exponential in the task count. The new fixtures are synthetic and small; the anonymous-demand relaxation can omit interior-window assignment requirements. The inherited large correction schedules remain unchanged, and no physical, coherent, hardware, or Lean verification was performed. The inherited CCG-14 coherent suite remains 28/33. A useful next generic mathematical gate is stronger anonymous demand feasibility using interval assignment, followed by measured search scaling on generic task DAGs.
