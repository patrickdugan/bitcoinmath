# CCG-18H: Exact activation budgets and priced production bounds

Status: exact generic scalar-prefix activation-budget theorem, polynomial calendar DP, Pareto dominance, and bounded independent validation. Parent: [CCG-18G](CCG18G.md), commit `c827e25e0096ac6da5ad581a0a038e028ae32af1`. The deterministic abstract task, bank and nonnegative price assumptions of CCG-18A remain unchanged. All experiments use synthetic generic calendars.

## 1. Fixed production words and budget feasibility

Fix the entire activation word (on/off at positive period multiples). Starting from stock x and warm age a, offered batches are deterministic. CCG-18G's maximal cumulative service proof applies with the same offered batches in both trajectories: forbid voluntary disposal, clip deposits to H, and greedily withdraw as much as stock, port cap J and upper cumulative bound U_u permit. If any trajectory for that word meets the lower bounds L_u, so does the greedy trajectory. Conversely the greedy trajectory is admissible when it meets the bounds and terminal total N.

Let q be cumulative service before a cycle and s=q+stock. For a chosen action let b be its offered batch and a' the resulting warm age; at non-opportunities b=0 and a'=a. The exact greedy transition is

    s' = min(s+b,q+H),
    q' = min(U_u,q+J,s').

Drop a successor when q'<L_u. Initially q=0,s=x,age=a. At the end require q=N.

**Theorem 1.** The minimum number K* of active opportunities among feasible words is the optimum of a DP over (u,q,s,a), with transition cost one for active and zero otherwise. Feasibility under a budget K is equivalent to K>=K* with K* finite. More generally, attaching nonnegative prices alpha per active opportunity, sigma per cold startup and gamma per full offered batch gives the exact priced-production optimum W*. Proof: fixed-word greedy feasibility represents every feasible activation word. Induction over the deterministic transitions proves that keeping the least accumulated cost per state preserves the optimum. Parent pointers reconstruct a word.

The per-layer state bound is (N+1)(H+1)(W+1), since s-q lies in [0,H]. Each state has at most two outgoing transitions. With integer indices and dense tables the unpruned recurrence takes O((T-t)(N+1)(H+1)(W+1)) time and rolling storage without the horizon factor. This is polynomial in numerical bounds, not their binary encoding. The sparse implementation uses maps, and optional witness storage retains parent chains.

## 2. Pareto reduction

At equal time and warm age, a label with q_h>=q_l, s_h>=s_l and paid cost c_h<=c_l dominates. Following any common future activation word gives identical ages, batches and incremental production charges. Both transition maps are coordinatewise nondecreasing in q and s, so the higher label meets every lower bound met by the lower one; it cannot exceed the common upper bounds. At the terminal cycle both serve N if the lower succeeds. This proves safe deletion. Equal-age grouping is deliberate: warmer labels can offer extra batches which carry positive prices.

After exact-state merging, sort each age group by descending q and descending s. Compress distinct s coordinates in descending order. A Fenwick prefix-minimum tree queries the cheapest retained label with s>=s_current; sorted q guarantees q>=q_current. Discard when that cost is at most the current cost, otherwise retain and update. Every discarded label has a retained witness; any possible dominator occurs earlier. This computes the undominated frontier in O(F log F) time and O(F) space for F candidates per layer. The pruning overhead can outweigh saved transitions.

## 3. Stronger bank-cost lower bound

Let C_hold be CCG-18G's mandatory nonterminal holding charge and beta=min(M,V,D). Every feasible word with n offered batches and N withdrawals satisfies

    overflow + voluntary disposal + terminal stock = x+B*n-N.

Their charges, counting only the final holding cycle, are at least beta*(x+B*n-N). Add activation/startup charges and C_hold. Thus with alpha=O, sigma=S and gamma=beta*B,

    C_budget = C_hold + W* + beta*(x-N).

The constant offset can be negative; the complete bound is nonnegative. Each feasible word incurs at least the prior aggregate counting floor, including the minimum batch count, necessary warm-up and cold startup if needed. Therefore C_resource <= C_budget <= C_prefix. Infeasibility is decided first by CCG-18G's linear scan. When all three production prices vanish the old resource bound suffices. Adding the same task-area charge gives the corresponding admissible hierarchy for the joint search.

Minimum active count need not minimize priced production. A one-slot bank with opportunities 1,2,3,4, unit batches, W=1, fixed unit demands at 1,3,4, active price 1 and startup price 10 has K*=3. Three active opportunities require two startups: a single three-cycle run cannot cover both the demand at 1 and the demand at 4, because serving at 3 empties the one-slot bank. Four consecutive activations cost 14 with a single startup, the exact weighted optimum. The receipt contains independent witnesses for both objectives. An initial attempted two-demand control failed to separate the objectives because storage could bridge the idle cycle; the corrected three-demand control was replayed.

## 4. Independent validation

Run `node joint18h.js > regenerated18h.json` then `cmp joint18h_receipt.json regenerated18h.json` (Node 18+, no dependencies). The source was executed in V8 in this session. The independent suite retains 1001 four-cycle window multisets and 45 profile/origin/initial-state configurations from CCG-18G plus the explicit fragmentation fixture. Its oracle enumerates fixed service traces and every activation/disposal history, accumulating active counts, startups, offered batches, full cost, and a mask of attainable exact active counts. It never uses greedy service or the new dominance rule. It caches by full trace within each fixed configuration.

All 45046 cases (18013 feasible, 27033 infeasible) match both production optima in unpruned and Pareto modes. All 90092 paired pruning comparisons, 153158 budget decisions and 72052 concrete finite witness replays pass. The new bound lies between the old resource bound and full prefix optimum throughout. Minimum activation exceeds the aggregate count on 5873 feasible cases, weighted cost exceeds its aggregate floor on 5964, and the new bound improves the resource bound on 5964. It equals the finite prefix optimum on 6434. The independent oracle visits 79906 recursion nodes and 38531 complete feasible histories, counting each cached trace solve once.

| Mode | States | Transitions | Pareto removals | Peak retained | Peak raw | Fenwick steps |
|---|---:|---:|---:|---:|---:|---:|
| activeFull | 224581 | 374008 | 0 | 10 | 10 | 0 |
| activePareto | 224581 | 374008 | 926 | 10 | 10 | 486672 |
| weightedFull | 224581 | 374008 | 0 | 10 | 10 | 0 |
| weightedPareto | 224581 | 374008 | 2086 | 9 | 10 | 485512 |
| bound | 133911 | 242748 | 2086 | 9 | 10 | 356939 |

## 5. Integrated search

Retain all 1114 previous synthetic task-DAG fixtures and the independent absolute-start/fixed-trace factory oracle. Compare eager exact, lazy prefix, lazy resource, lazy budget, and lazy budget through prefix. All expansions refine to the exact independent-window bound. The new DP supplies an intermediate bound only.

| Policy | Expansions | Pops | Requeues | Strong misses | Bank transitions | Production states | Production transitions | Pareto removals | Fenwick steps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| eager | 6539 | 6539 | 0 | 25736 | 289478 | 0 | 0 | 0 | 0 |
| lazy_prefix | 6539 | 6543 | 3 | 6540 | 289553 | 0 | 0 | 0 | 0 |
| lazy_resource | 6539 | 8598 | 2058 | 7241 | 220529 | 0 | 0 | 0 | 0 |
| lazy_budget | 6539 | 8564 | 2024 | 7207 | 220272 | 113252 | 194776 | 3158 | 325042 |
| lazy_budget_prefix | 6539 | 8564 | 2024 | 6540 | 220272 | 113252 | 194776 | 3158 | 325042 |

All 5570 solver/oracle comparisons pass (807 feasible, 307 infeasible). All 50526 interval checks, 4057 incumbent replays and 90 bounded rerun checkpoint comparisons pass. The new initial bound improves the resource bound on 0 fixtures and equals the prefix bound on 859 (including infinity); initial feasibility agrees throughout. No nonzero finite incumbent gap is observed. Production counters exclude the resource scan and full prefix/EDF bank computation. Fenwick steps exclude sorting, compression, allocations and map operations. These are deterministic work counters, not elapsed-time or memory-byte measurements.

## 6. Scope

Exact activation-budget and priced production optimization is solved for the scalar prefix relaxation. Holding/disposal optimization, independent-window assignment and full task precedence/width still require the stronger solvers. Pareto pruning is optional and the DP can grow with demand, capacity and horizon. All tests remain small synthetic generic calendars. No inherited large correction experiment, hardware, coherent simulation, physical calibration, Lean proof or independent human review was performed; the inherited coherent suite remains 28/33. The next generic gate is cycle-opportunity compression and comparison of actual runtime on larger synthetic calendar families.
