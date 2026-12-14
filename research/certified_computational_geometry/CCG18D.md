# CCG-18D: Exact Hall/EDF window relaxation for generic calendar scheduling

Status: interval assignment theorem, exact earliest-deadline-first (EDF) queue DP for the independent-window bank relaxation, and bounded independent tests. Parent: [CCG-18C](CCG18C.md), commit `9dca32df3b4381b9761b338a2a073d802159e25f`. The calendar and bank assumptions are inherited from CCG-18A. Only generic synthetic task DAGs are used.

## 1. Exact assignment criterion

For N unit withdrawals, each labeled job i has an inclusive integer release/deadline window [e_i,l_i]. Let q_u be a nonnegative integer withdrawal trace within the common finite horizon, with sum q_u=N. The trace is assignable if and only if, for every inclusive subinterval [a,b],

    sum_(u=a)^b q_u >= #{i : a <= e_i <= l_i <= b}.

Necessity: jobs whose entire windows lie in [a,b] must use slots within it. Sufficiency: make a bipartite matching graph from jobs to q_u copies of time u, with edges exactly for membership in a job's window. For any set S of jobs, form the union of their windows as subsets of the integer time line and decompose it into maximal contiguous components. Each job in S lies in one component; for each component its total number of contained jobs from the full instance is at least the number of jobs from S in that component. The displayed inequalities imply that the total number of slot copies in those components is at least |S|. This is precisely Hall's condition for S. A matching covering all jobs exists, and equality of total slots and jobs makes it use all slots. QED.

The prefix lower/upper envelope from CCG-18C is a subset of these requirements: the lower prefix bound is the inequality on a prefix, and the upper prefix bound follows from the inequality on its complementary suffix and total demand equality. Interior subintervals carry additional information.

## 2. EDF canonicalization

For a fixed q, each cycle u releases all jobs with e_i=u, then assigns its q_u slots to the released unfinished jobs in nondecreasing deadline order. Reject if there are too few ready jobs or any unassigned job has deadline <=u after service. Accept if all jobs are assigned by the horizon.

**Theorem.** This procedure accepts exactly the assignable traces.

Proof by exchange. Suppose a valid matching agrees with all earlier service choices and consider the next slot at u. Let i be the ready unfinished job with earliest deadline, and j the job assigned to that slot by the matching. If i differs from j, the matching assigns i to a current or later slot v. Job j was released by u and has l_j>=l_i>=v, so it is eligible at v. Job i is eligible at u. Swap their assignments. Repeating establishes agreement at every slot. Thus an assignable trace cannot fail the greedy rule. A successful greedy assignment is itself a matching. Equal deadlines can use any tie-break. QED.

A pending queue keyed by distinct deadlines is sufficient: for each deadline d, keep the number of already released but unserved jobs of that deadline. Future releases are fixed by the entire multiset of paired windows. At u, add scheduled releases, then choose a count k between the number due at u and min(J,total ready,available stock). Remove k units from the smallest occupied deadline buckets. All due jobs must be served; a terminal nonempty queue is infeasible. Induction and EDF canonicalization show this represents exactly every assignable count trace.

## 3. Exact bank relaxation and complexity

Append inventory x and warm age a to the deadline histogram at each time. Retain the original activation, warm-up, full-batch arrival, capacity clipping, voluntary disposal, holding and port constraints. Enumerating production/disposal actions and the canonical EDF service count computes the optimal bank cost R_EDF over all assignable independent-window traces. It is exact for this relaxation, since EDF changes only job identities, not the count trace or bank charges.

If N_d is the number of jobs with deadline d, the number of pending histograms is at most product_d (N_d+1); hence a loose per-layer state bound is (H+1)(W+1) times that product. At most 2(H+1)(J+1) bank-action/service pairs are considered at an opportunity, with histogram operations linear in the number of distinct deadlines. The product can be exponential, whereas the CCG-18C prefix relaxation keeps only a scalar cumulative count. Grouping equal deadlines can reduce the state space considerably. This implementation precomputes admissible queue successors for each visited DP state, caches by time, pending histogram, stock and age, and shares memo tables across matching **paired** window multisets. Caching by just the two marginal release/deadline arrays would lose information.

Let A be the inherited precedence-based remaining area lower bound. Every original feasible joint continuation gives an assignable window trace, so

    h_prefix <= h_EDF = lambda*A + R_EDF <= V_joint.

The stronger bound can be infinite even when the prefix relaxation is finite. It leaves task-to-task precedence correlations and the full reserved-width profile relaxed. The inherited global best-first certificate holds for either admissible heuristic.

## 4. Exact gap and state-memory examples

For windows [1,3] and [2,2], service at 1 and 3 passes the prefix envelope but violates the singleton Hall inequality at 2. For windows [1,4] and [2,3], histories serving one job at 1 or serving one job at 2 both have cumulative service one through cycle 2. In the first history the pending deadline is 3; in the second EDF leaves deadline 4. The same future service of one job at 4 is invalid for the first and valid for the second. A scalar cumulative-count state therefore does not suffice to recognize assignability exactly.

The integrated cost-gap fixture uses T=5, windows [2,4] and [3,3], one-unit batches/capacity/ports at positive even cycles, unit active and holding costs, zero other bank charges, and task area price one. The prefix relaxation can withdraw at 2 and 4, paying no holding. EDF enforces service at 3 and pays a holding cycle. The separate integrated infeasibility fixture has two singleton windows at cycle 3 with only one service port. Its one broad window [2,4] and two singleton windows [3,3] allow anonymous service at 2, 3 and 4 under prefix counts, but no actual window assignment is possible. An earlier revision used four jobs in three single-port cycles, which made even the prefix relaxation infeasible; the corrected three-job control isolates the Hall constraint. Both fixtures are included in the receipt.

## 5. Verification

Run `node joint18d.js > regenerated18d.json`, then `cmp joint18d_receipt.json regenerated18d.json` (Node 18+, no dependencies). This session used V8 and did not invoke standalone Node.

Independent assignment tests enumerate all 1001 multisets of at most four windows on four cycles, and every count trace with at most two units per cycle and total equal to the window count. An exhaustive labeled-job backtracking matcher is compared against interval Hall and EDF on 17696 pairs (5634 assignable); 567 satisfy the prefix envelope while lacking an assignment. Independent factory histories for fixed traces serve as the cost oracle across six initial bank/profile configurations. All 6006 EDF bank comparisons pass (1537 feasible, 4469 infeasible). Relative to prefix-only optimization, 30 have a strictly larger finite bound and 4 additional cases certify infeasibility. The receipt records a finite strict witness and the explicit window/history examples.

The integrated search adapts the CCG-18C calendar and certificate implementation with two modes, prefix and EDF, and retains the independent absolute-start/fixed-demand factory oracle. It compares on 1090 fixtures: 1024 original three-task fixtures, 48 four-task fixtures, 16 five-task fixtures and two designed fixtures. Both modes match all exact optima (783 feasible, 307 infeasible); 8016 intermediate/final certificate snapshots and 1566 incumbent replays pass. The initial EDF bound is stronger on 2 fixtures (1 finite improvements and 1 new infeasibility certificates). It equals the finite optimum in 658 fixtures. Full selected examples and work counters appear in the receipt.

| Mode | Expanded | Generated | Peak live queue | Relaxation states | Relaxation transitions | EDF queue successors |
|---|---:|---:|---:|---:|---:|---:|
| envelope | 5972 | 27723 | 80 | 101006 | 255035 | 0 |
| edf | 5966 | 27682 | 80 | 100953 | 254723 | 135813 |

Counts include initial bound evaluation and search; relaxation counters are cache-miss work, and EDF successor count is extra queue work. They do not measure elapsed time or memory bytes. Dominance is disabled in both matched modes. The complete source embeds the pinned parent's generic search with the new heuristic; the older artifacts remain unchanged.

## 6. Boundary

Exact independent-window matching is solved; full joint task precedence, width and bank cost still require search. Histogram growth can outweigh stronger pruning, and small synthetic results cannot establish large-scale speedup. No inherited correction schedule, hardware execution, physical calibration, coherent simulation, Lean proof or independent human review was performed. The inherited CCG-14 coherent suite remains 28/33. A next generic mathematical gate is a hybrid heuristic that selectively invokes EDF only on window signatures with potentially binding interior Hall constraints, with measured generic scheduling cost and exactness retained.
