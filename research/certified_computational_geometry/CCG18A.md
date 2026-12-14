# CCG-18A: Joint calendar state sufficiency and two earliest-start counterexamples

Status: exact finite-horizon state sufficiency theorem for synthetic task DAGs, exhaustive bounded comparisons, and two counterexamples to an earliest-start-only objective reduction. This is a standalone mathematical subproblem of CCG-18. The larger inherited correction experiment is unchanged.

Parent: [CCG-17](CCG17.md), commit `4b96ff506378bcf76eea4b7ca5c4dd511ee9b1ab`. CCG-17 proves componentwise earliest starts for a fixed demand order under always-on supply. CCG-16 solves factory activation and disposal for fixed timestamps. Joint cost minimization must also consider deliberate waiting.

## 1. Model

Use integer cycles t=0,...,T-1 and an externally fixed terminal horizon T. A task i has positive integral duration d_i, release r_i, and demand m_i in {0,1} at its start. A DAG edge (i,j,l) requires s_j >= s_i+d_i+l with nonnegative integer lag l. Simultaneous starts respect a demand-port cap J. Every task must finish by T.

A deterministic interval (i,j,w) charges w reserved slots from s_i through s_j+d_j-1, for i=j or i preceding j in the DAG. Such intervals model task-local workspace and live producer-to-consumer storage. Their total instantaneous weight must be <= C, and their sum over cycles is charged at lambda per slot-cycle. This is an assumed abstract interval contract, without a claim of quantum scratch allocation or physical fidelity.

The bank starts empty and cold. At positive multiples of P, choose activation on/off. Consecutive active opportunities increment warm age up to W >= 1; off resets age to zero. If the new age reaches W, B units arrive, clipped to H before voluntary disposal and withdrawals. Voluntary disposal is allowed at opportunities after clipping, even if off. Starts withdraw at that cycle after the opportunity. Holding is charged on post-withdrawal stock. There is no terminal opportunity, salvage credit, or terminal stock requirement. Costs O,S,M,V,D,lambda are nonnegative integers (active opportunity, startup, holding, forced overflow, discard, interval area).

## 2. Exact sufficient state

At the beginning of t, give each task a code: unstarted, running with remaining duration, or completed with age since finish capped at L=max edge lag (zero for an empty edge set). Append bank inventory x and previous warm age a. This is a sufficient state for the remaining fixed-horizon problem.

Proof. Readiness depends on the release, t, and completed predecessor ages; capping at L preserves every lag comparison. Running durations and the chosen subset of starts determine the next task vector, including simultaneous completions. The active interval weight depends only on whether each producer has started and its consumer has completed, including the new starts. The subset also determines demand. Factory choices depend only on t, x and a; their feasibility and costs follow directly from the clipping, disposal and withdrawal rules. Holding and interval area are additive. Thus two histories at the same t with the same full state admit identical future actions, state updates and future incremental costs. Keeping only the least accumulated cost for each state preserves an optimum by induction across cycles. Minimize over terminal states with all tasks complete. A predecessor witness reconstructs an attaining schedule and action word. QED.

A direct implementation enumerates subsets of eligible tasks and all activation/disposal actions. It merges exact full states, including time layer, stock and warm age. With n tasks, the number of task vectors is bounded by product_i (1+d_i+L+1), so a loose state-layer bound is (H+1)(W+1) times that product; the branching bound is 2^n * 2(H+1). This is exponential in task count; no scalable search result follows. A completed-set-only key would lose lag readiness, running durations, inventory and warm history. Memory occupancy here is deterministic from the full task vector, so no separate identity for every stored slot is needed.

## 3. Two counterexamples

In the receipt both counterexamples preserve the magic-demand order (one demanded task) and exact completion time. All numbers use the fixed-horizon convention.

| Witness | Earliest starts | Delayed starts | Finish | Earliest cost | Joint optimum |
|---|---|---|---:|---:|---:|
| Inventory residue | (2,4) | (4,4) | 5 | 4 | 2 |
| Interval occupancy | (0,3) | (2,3) | 4 | 5 | 3 |

Inventory: one unit-demand task and an independent non-demand tail released at cycle 4, both of duration one. Production opportunities at 2 and 4; batch and capacity two, one opportunity warms the factory. Activation costs one, residual holding costs one per cycle, discard costs ten. The earliest demand leaves one residual unit through three cycles. Delaying to the last opportunity leaves it for one cycle, with the same final finish.

Occupancy: a unit-duration producer precedes a unit-duration consumer released at cycle 3. One unit of reserved workspace remains live from producer start to consumer finish. The consumer demands one unit. Earliest producer execution charges four slot-cycles; starting at 2 charges two. The production cost is one in either case. Both witnesses have independently enumerated optimal costs, and their complete parameters and attaining action words are archived.

These examples show that evaluating only the componentwise earliest schedule for each order is insufficient for joint activation/holding/occupancy cost, even at unchanged completion. The fixed-order timing theorem remains intact.

## 4. Bounded independent verification

Run `node joint18a.js > regenerated18a.json` (Node.js 18+, no dependencies), then `cmp joint18a_receipt.json regenerated18a.json`. The source contains a calendar DP, an independent absolute-start enumeration with exhaustive factory histories per distinct demand trace, and a concrete witness ledger. The grid has all eight forward-edge masks and eight demand masks on three topologically indexed vertices, two lag patterns, two duration patterns, two bank contracts and two interval caps, at horizon six. All 1024 feasibility and optimal-cost comparisons pass (732 feasible, 292 infeasible); every feasible DP result is independently replayed. Two additional explicit witnesses pass. The receipt counts 53448 complete candidate start vectors and 118093 factory-oracle recursion nodes including the witnesses. The maximum DP layer contains 252 states. Counters include the witness checks where applicable. Tests execute in a V8 JavaScript isolate; the Node replay command is supplied but Node itself was not invoked here.

## 5. Boundary

The next mathematical question is proving sound dominance between *different* full states, including how a stored unit's value changes with future holding/overflow costs and how lag-age and workspace lifetimes constrain dominance. This bounded oracle is a reference for such proofs. The CCG-17 inherited correction schedules have not been rerun or optimized in this stage. No physical factory calibration, layout, hardware execution, coherent simulation, Lean proof or independent human review is claimed. The inherited coherent suite remains 28/33. No cryptographic inference follows.
