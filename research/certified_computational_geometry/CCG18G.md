# CCG-18G: Linear-time resource feasibility and inventory-cost certificates

Status: generic finite-horizon independent-window calendar theorem, linear-time resource lower bound, exact prefix feasibility classifier, and independent finite validation. Parent: [CCG-18F](CCG18F.md), commit `1367ce5c01147905a1552fe50abbaf957f23f1d8`. All contracts retain the deterministic abstract task, bank and nonnegative integer price assumptions of CCG-18A. No application-specific large schedule is used.

## 1. Greedy maximal cumulative service

Use cycles u=t,...,T-1, cumulative demand bounds L_u,U_u, and service cap J. The initial stock x is between zero and bank capacity H; the initial warm age a is between zero and W. At positive period multiples choose an active or inactive factory; after W consecutive active opportunities a full B-unit batch arrives at each active opportunity. Capacity clipping precedes optional disposal and withdrawals. Let N=L_(T-1)=U_(T-1).

Consider the always-active, no-voluntary-disposal trajectory. At each cycle, after any deposit/clipping, serve as much as stock, J and U_u permit. Denote its cumulative withdrawals by G_u and its post-withdrawal stock by r^g_u. This trajectory respects upper bounds and the port contract, though it might miss a lower bound. Its production at opportunity u is b_u in {0,B}; every other factory word produces at most b_u at that opportunity, since continuous activation maximizes warm age.

**Theorem 1.** For any upper-bound-feasible bank trajectory (without imposing lower bounds), G_u >= Q_u and G_u+r^g_u >= Q_u+r_u for every cycle.

Proof. Induct from initial cumulative withdrawals zero and common initial stock. Let S=Q+r represent withdrawals plus currently retained stock. At an opportunity with offered batch b, clipping and disposal transform S to at most min(S+b,Q+H), with equality when no voluntary disposal occurs. At a non-opportunity S is unchanged. This map is nondecreasing in S, Q and b. The greedy trajectory therefore has at least the comparison trajectory's post-production available cumulative supply. Any service decision obeys Q_new <= min(U_u,Q_old+J,S_new). Greedy attains this minimum and does not change S_new during service. Each argument of the minimum is at least its comparison value by induction, except the shared U_u. Both inequalities follow. QED.

**Corollary.** The scalar prefix-envelope bank relaxation is feasible iff G_u>=L_u everywhere. If the inequalities hold, the greedy trajectory itself attains them, and G_(T-1)=N. Otherwise the theorem rules out every alternative. This gives an exact O(T-t) feasibility test under the stipulated production and disposal contract, without optimizing costs. The stronger independent-window Hall relaxation may still be infeasible.

## 2. Mandatory inventory holding

Tighten the lower cumulative envelope backwards by the port cap: L'_last=L_last, L'_u=max(L_u,L'_(u+1)-J). Every feasible cumulative trace obeys Q_u>=L'_u. Define a second backward recurrence

    R_last=N,
    R_u=max(L'_u,R_(u+1)-b_(u+1)).

Expanding this recurrence gives R_u=max over v>=u of L'_v minus the gross always-on production in (u,v]. Any feasible continuation from the end of cycle u must serve at least L'_v by v, using only current stock plus future gross production. Thus Q_u+r_u>=R_u. By Theorem 1,

    r_u >= max(0,R_u-G_u).

Before the first opportunity for voluntary disposal, no clipping or disposal has happened, so r_u=x-Q_u>=x-G_u as well. Combine these two bounds using max, and sum them over all cycles except the final one to obtain A_hold. The cost M*A_hold is unavoidable nonterminal holding. The recurrence ignores future disposal costs and bank-capacity losses, hence may be conservative.

## 3. Conservation and the cost certificate

Let n_min=ceil(max(0,N-x)/B). Every attaining bank word must produce at least n_min full batches by conservation. At least n_min+max(0,W-1-a) active opportunities are necessary if n_min>0, and at least one startup if a=0 and n_min>0. This is the previous counting lower bound C_count (zero if n_min=0).

For a feasible word with n>=n_min actual full batches, let F and D' count forced overflow and voluntary discards, and r_end be terminal stock. Conservation gives

    F + D' + r_end = x + n*B - N >= x + n_min*B - N = E.

Here E>=0. Overflow, disposal and last-cycle holding cost at least min(V,D,M)*E, respectively using the forced overflow, voluntary disposal and holding prices. This sum charges terminal holding only, leaving the earlier mandatory holding cost separate.

**Theorem 2.** For a feasible prefix language the following is an admissible bank-cost bound:

    C_resource = C_count + M*A_hold + min(V,D,M)*E.

If the greedy feasibility test fails, define C_resource=infinity. Adding the unchanged nonnegative weighted precedence-area bound yields

    h_count <= h_resource <= h_prefix <= h_exact_windows <= V_joint.

In particular h_resource and h_prefix are simultaneously infinite whenever the task geometry is feasible and the abstract prefix bank problem is infeasible. The cost bound needs nonnegative prices and no uncharged terminal stock outside the stated horizon. A positive min(V,D,M) is required for a nonzero excess charge; terminal stock is charged by holding in the final cycle. The implementation excludes the terminal cycle from A_hold to prevent double-counting. Each scan uses O(T-t) work and storage, after the cumulative envelopes are available.

## 4. Independent bank validation

Run `node joint18g.js > regenerated18g.json`, then `cmp joint18g_receipt.json regenerated18g.json` (Node 18+, no dependencies). This session used V8; standalone Node was not invoked.

The independent suite enumerates 1001 multisets of at most four windows on four cycles. It uses 45 bank/initial-state/origin configurations (five profiles, three origins, three initial stock/age choices), including batch larger than capacity, warm-up, zero prices, positive overflow/disposal costs, and limited ports. For each fixed trace it exhausts all activation/disposal histories, caching independently by the full trace within a configuration. It compares all prefix-feasible trace costs, checks exact feasibility, and independently computes maximum cumulative service over all upper-only feasible traces with total at most N. The bound is also checked against per-cycle minima of stock over all feasible histories.

All 45045 bank comparisons pass: 18012 feasible and 27033 infeasible. Relative to the old production count, there are 8730 strictly stronger finite bounds and 9643 additional infeasibility certificates; 5999 resource bounds equal the finite prefix optimum. All 45045 independently enumerated upper-only maximum trajectories, 76073 feasible prefix trace dominance checks and 54036 per-cycle mandatory-stock checks pass. The receipt records finite improvement, infeasibility, holding and conservation witnesses. The oracle enumerates 79893 factory-history recursion nodes (memoized by fixed trace across window families).

## 5. Integrated search

Retain all 1114 previous generic DAG fixtures and the independent absolute-start/fixed-trace factory oracle. Compare eager exact independent-window bound, lazy prefix to exact, lazy count to exact, lazy resource to exact, and lazy resource through prefix to exact. Every expansion uses the exact independent-window lower bound after refinements. CCG-18F's queue certificate and budget reruns are retained; dominance remains disabled to isolate heuristic effects.

| Policy | Expansions | Live pops | Peak live frontier | Requeues | Strong bound misses | Bank DP states | Bank DP transitions | Resource calls | Resource scan steps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eager | 6539 | 6539 | 196 | 0 | 25736 | 112300 | 289478 | 0 | 0 |
| lazy_prefix | 6539 | 6543 | 196 | 3 | 6540 | 112452 | 289553 | 0 | 0 |
| lazy_count | 6539 | 11501 | 207 | 4471 | 8802 | 92037 | 228898 | 0 | 0 |
| lazy_resource | 6539 | 8598 | 196 | 2058 | 7241 | 87623 | 220529 | 18255 | 117210 |
| lazy_resource_prefix | 6539 | 8598 | 196 | 2058 | 6540 | 87623 | 220529 | 18255 | 117210 |

All 5570 full optimum/feasibility comparisons pass (807 feasible, 307 infeasible). The 53502 certificate checks, 4057 incumbent replays and 90 actual bounded rerun checkpoint comparisons pass; 53 reruns stop before certification. The resource initial bound improves on counting in 309 fixtures (253 finite increases and 56 new infeasibility certificates), and equals the prefix bound in 859 fixtures (including infinite values). Root resource and prefix feasibility agree in every fixture. The exact oracle enters only assertions, not bound computation or search decisions.

Counters record deterministic work, not measured time. Resource scan steps count forward cycles and the final holding-bound scan, excluding the two backward recurrences and allocations; they are not a complete instruction count. Bank DP counters exclude resource scans. Exact bound misses may be discharged internally by the scalar DP or window classifier; EDF fallbacks are separately recorded. No policy is claimed uniformly fastest.

## 6. Boundary

The exact prefix feasibility theorem and resource lower bound are generic finite-calendar results. Independent window assignments, task-to-task correlations, and actual width still need the inherited stronger relaxations/search. The resource price bound need not equal even the scalar prefix bank optimum. All tests remain synthetic and small; no inherited large correction schedule, physical calibration, hardware, coherent simulation, Lean proof or independent human review was performed. The inherited coherent suite remains 28/33. A next generic gate is to refine the lower bound using exact fixed-prefix feasibility under a budget on production opportunities and to measure the cost of the extra certificate against the saved queue work on larger synthetic workloads.
