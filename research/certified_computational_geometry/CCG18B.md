# CCG-18B: One-sided inventory prices and certified state dominance

Status: generic deterministic finite-horizon task-calendar theorem, independent exhaustive checks, and exact state pruning on the CCG-18A synthetic grid. Parent: [CCG-18A](CCG18A.md), commit `cc363b4c2ab2207c78f3df061574cd7912061337`. All costs and assumptions retain its abstract calendar contract. No inherited large correction trace was used.

## 1. A one-sided surplus potential

Let t denote the beginning of a cycle, before production and withdrawals. Let V_t(z,x,a) be the minimum remaining cost from task vector z, bank stock x and warm age a, with infinity for infeasibility. Use the same fixed horizon T, nonnegative prices, positive period P and warm threshold W, full batches B, capacity H, post-clipping voluntary disposal only at opportunities, and zero terminal inventory cost or requirement as CCG-18A.

Define k_T=0 and, backwards for 0<=t<T,

    k_t = M + k_(t+1)                              (no opportunity),
    k_t = max(V, min(D, M + k_(t+1)))              (opportunity).

Here V without a time subscript is the forced-overflow unit price, D is the voluntary-disposal unit price, and M is the holding unit price. The letter k is a certificate price, not a market price or an exact marginal value.

**Theorem 1.** For x_h>=x_l with common task vector and warm age, if the lower-stock continuation is feasible, the richer continuation is feasible and

    V_t(z,x_h,a) <= V_t(z,x_l,a) + (x_h-x_l)*k_t.

Proof. Follow any feasible lower-stock schedule and activation word. Initially the surplus is delta=x_h-x_l. At a non-opportunity use the same withdrawals, paying M*delta additional holding and retaining delta. At an opportunity with equal production, clipping removes p surplus units (0<=p<=delta), contributing p*V extra overflow. Replicate the lower bank's voluntary discard and withdrawals. Before withdrawals, either discard all remaining surplus or keep it; choose whichever gives the smaller unit bound D or M+k_(t+1). In the latter case the post-withdrawal surplus is delta-p; in the former it is zero. In either case the extra immediate cost plus next surplus potential is at most p*V+(delta-p)*min(D,M+k_(t+1)) <= delta*k_t. Base case: no terminal charge. Backward induction gives a feasible richer continuation within the stated bound. Other charges are identical. Minimizing over the lower continuation proves the theorem.

The use of max at production is necessary for this proof because overflow is charged before voluntary disposal. For example zero disposal price alone cannot justify treating surplus as free when overflow is costly. The recurrence is a conservative upper bound, even when a cheaper adaptive activation choice exists.

## 2. Warm-age and task-progress extension

For a_h>=a_l, enumerate remaining production opportunities u_1<u_2<... in [t,T). Define

    E_t(a_h,a_l) = B * sum_{j: a_h+j>=W>a_l+j} k_(u_j).

Only opportunities within the horizon appear. Follow the same lower-state activation word. During its initial uninterrupted active run, the richer warm age can cause extra batches precisely at a subset of the displayed indices. The first off opportunity resets both ages, after which production and startup decisions coincide. Before that reset, the richer age incurs no additional startup cost. At an extra-batch opportunity, the same argument in Section 1 applies to the incoming surplus plus B. Its additional potential charge is bounded by B*k_(u_j). Summing all possible extra-batch charges yields the displayed E bound. In particular warm age is a useful state coordinate even when the starting inventory is equal.

For task vectors z_h,z_l, require the same started set. For each started task, require the richer vector to be at least as advanced: running with weakly less remaining time, completed instead of running, or completed with weakly greater capped age. All unstarted tasks remain unstarted in both vectors. The higher-progress vector can copy every future start of the lower vector. Every predecessor completes no later and each lag is respected. Durations and release times of future tasks are identical. The reserved interval weight cannot increase: an already-started producer is active in both histories, and its consumer can finish earlier in the higher-progress history; unstarted producers retain the same future starts. Width feasibility and the deadline therefore carry over. Both histories make the same future withdrawals. This proves

    V_t(z_h,x_h,a_h) <= V_t(z_l,x_l,a_l)
                          + (x_h-x_l)*k_t + E_t(a_h,a_l)

whenever the lower continuation is feasible and inventory, warm age and task progress satisfy the stated ordering. Nonnegative interval prices are required. Running and completed tasks have already paid their start demand, which explains the same-started-set restriction.

**Corollary (label pruning).** If their already-paid costs c_h,c_l satisfy

    c_h + (x_h-x_l)*k_t + E_t(a_h,a_l) <= c_l,

the lower label may be removed. For a feasible lower label, replace its continuation with the one constructed above. For an infeasible lower label no terminal solution is lost. Sequential removal uses a currently retained witness, so ties cannot delete all mutually dominating labels. Repeated replacement preserves some terminal optimum.

## 3. Bound limitations and explicit witnesses

* Extra stock can increase cost. With no opportunity before the terminal horizon and no future demand, one extra unit costs exactly M*(T-t); the upper bound is attained.
* Extra stock can restore feasibility at a cycle without a production opportunity. There is no finite two-sided Lipschitz bound that includes infeasible states.
* Even among feasible states, the reverse cost difference is unbounded in terms of M,V,D and the horizon alone: take one remaining production opportunity, one unit of demand, initial stocks zero and one, all three inventory prices zero, and arbitrary active price O. The poorer bank pays O, the richer bank pays zero. The receipt samples O=1000000. A reverse bound would need additional parameters and a feasibility condition.
* A warmer factory can increase total cost. With W=2, one-unit batches and capacity, horizon cycles 1 and 2, demand only at 2, M=1,D=V=2 and zero activation/startup prices, age zero produces only at 2 and costs zero. Age one either carries the extra unit from 1 or pays to discard it. Its optimum is one; the certificate bound is two.

## 4. Independent verification

Run `node joint18b.js > regenerated18b.json`, then `cmp joint18b_receipt.json regenerated18b.json` (Node 18+, no dependencies). V8 executed the source in this session; standalone Node was not invoked.

The independent bank oracle enumerates all activation/disposal histories from arbitrary initial bank states for a fixed demand word. The registered grid covers six price profiles, three periods, three warm thresholds, two batch sizes, three start phases and all 27 length-three demand words with entries 0,1,2. Capacity is two. It checks all ordered stock and warm-age pairs: 8748 fixtures, 332424 pairs, including 103200 feasible-lower pairs and 229224 infeasible-lower pairs. The four explicit witnesses also pass. Both signs of marginal cost occur (22030 increases, 11821 decreases among feasible-lower pairs).

A separate independent oracle enumerates absolute start vectors for the original 1024 CCG-18A three-task fixtures, and enumerates factory histories for each distinct legal demand trace. It compares the optimum to four calendar-DP modes and independently replays each feasible attaining schedule and action word. All comparisons pass (732 feasible, 292 infeasible; 2928 replays).

| Mode | Expanded states | Candidate transitions | Removed labels | Peak retained layer | Peak before pruning |
|---|---:|---:|---:|---:|---:|
| none | 92366 | 482868 | 0 | 252 | 252 |
| inventory | 92366 | 482868 | 2772 | 240 | 252 |
| inventory_warm | 78086 | 407417 | 26205 | 150 | 240 |
| progress | 69509 | 370904 | 35236 | 126 | 192 |

Expansion counts exclude the terminal layer; peak counts include it. The comparisons use identical fixture grids and price contracts. The progress mode includes all earlier dominance rules. Pairwise scans may cost more than the saved expansions; the receipt records comparisons, not a wall-clock acceleration claim.

## 5. Boundary and next gate

This proves a reusable sufficient dominance relation for the CCG-18A abstract calendar contract. The bound is deliberately one-sided and can be loose. The full task-vector state space remains exponential. Pruning over different started sets, stochastic supply, physical workspace coloring and actual large correction schedules have not been qualified. No new hardware, coherent simulation, Lean theorem or independent human review is claimed. The inherited coherent suite remains 28/33. The next generic mathematical step is to derive an order-aware admissible lower bound from relaxed future demand and interval lifetimes, then compare best-first search with these exact finite oracles.
