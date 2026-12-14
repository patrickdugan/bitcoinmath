# CCG-18I: Exact production-opportunity block compression

Status: generic deterministic scalar-prefix production theorem, compressed dynamic program, independent exhaustive validation, and synthetic scaling controls. Parent: [CCG-18H](CCG18H.md), commit `f3b29222187e4d2f21daf58d504ace821c8158af`. The abstract finite-calendar contract is unchanged. No inherited application-specific large schedule is used.

## 1. Exact no-arrival interval operator

Partition the remaining cycles into blocks [u,v), each starting at a production opportunity except a possible initial non-opportunity block. No production opportunity occurs strictly inside a block. At its beginning a fixed on/off decision determines the offered batch b (zero for a non-opportunity). With cumulative withdrawals q and cumulative available units s=q+stock, capacity clipping sets S=min(s+b,q+H). S is constant through the block under the fixed-word greedy contract of CCG-18H.

For j=u,...,v-1, define E_(u-1)=infinity and

    E_j=min(U_j,E_(j-1)+J).

Induction on the greedy service recurrence yields

    Q_j=min(S,q+J*(j-u+1),E_j).

Thus all lower cumulative requirements L_j are satisfied iff

    S >= S_min = max_j L_j,
    q >= q_min = max_j (L_j-J*(j-u+1)),
    E_j >= L_j for every j in the block.

All three conditions are necessary because a minimum exceeds L_j precisely when each argument does, and sufficient by the same identity. If they hold, the final state is

    q' = min(S,q+J*(v-u),E_(v-1)), s'=S.

The third condition is independent of the incoming state. A single scan compiles a block to its length, two thresholds, final envelope cap and intrinsic feasibility bit. Its state transition thereafter uses constant work. This preserves every intermediate lower bound, including a deadline that would be invisible to a terminal-only check.

The formula assumes constant port cap, cumulative nondecreasing envelopes, no arrivals inside the block, and the deterministic no-voluntary-disposal greedy service contract. It prices activation, cold startups and offered batches, not exact stock holding or disposal. The warm age is updated only at the first opportunity; it does not advance at ordinary cycles. The empty initial segment is omitted and the final partial block is included.

## 2. Compressed production DP

Apply the exact block operator to the same (q,s,age) labels and priced choices as CCG-18H. Merge labels with identical state at block boundaries; optionally apply the same-age Pareto rule. Every activation word has exactly the same feasibility and cost as in the cycle implementation. For an attaining word, replay the greedy recurrence within each selected block to recover the full cycle-by-cycle witness. Intermediate merging or dominance in the original cycle solver can change which tied word is selected; equality of optimal objective, not identity of tied words, is the contract.

Let K=T-t and B_op be the number of positive-period opportunities in the horizon plus one if a nonempty initial no-opportunity segment exists. Compiling all block descriptors costs O(K) time and O(B_op) additional storage for already supplied dense envelopes. With F=(N+1)(H+1)(W+1), the unpruned dense DP takes O(K+B_op*F) time and O(F+B_op) rolling storage, excluding optional witness retention and output. Each block has at most two branches. Sparse maps retain actual reachable labels. Optional Pareto pruning adds the sorting/Fenwick work per block, and is sound by the parent proof. This reduces calendar dependence when P is large; for P=1 there is little to compress.

## 3. Independent block and bank validation

Run `node joint18i.js > regenerated18i.json` and `cmp joint18i_receipt.json regenerated18i.json` (Node 18+, no dependencies). This session used V8, not standalone Node.

The block unit oracle directly iterates every cycle for all nondecreasing cumulative L,U with values in 0..4 and 0<=L<=U, lengths 1..5, four port caps, initial q from zero to first upper bound, stocks 0..3 and three offered batch sizes, with capacity three. All 820800 exact operator comparisons pass (436743 feasible, 384057 infeasible); 6457 cases would pass an end-only lower-bound check despite an earlier violation. The receipt records one such witness.

The CCG-18H independent fixed-trace factory-history oracle is retained on all 45046 bank cases, with both activation and weighted-production prices. Four added block modes (each objective, with and without Pareto reduction) match the independent oracle on 180184 comparisons, and both compressed and cycle-based intermediate cost bounds agree on every case. All 144104 concrete witnesses across cycle and block modes pass an independent per-cycle replay. All 153158 activation-budget decisions pass. The original resource hierarchy and fragmentation control remain intact.

| Mode | Expanded labels | Transitions | Pareto removals | Peak retained | Fenwick steps | Compile cycles | Blocks |
|---|---:|---:|---:|---:|---:|---:|---:|
| activeFull | 224581 | 374008 | 0 | 10 | 0 | 0 | 0 |
| activePareto | 224581 | 374008 | 926 | 10 | 486672 | 0 | 0 |
| weightedFull | 224581 | 374008 | 0 | 10 | 0 | 0 | 0 |
| weightedPareto | 224581 | 374008 | 2086 | 9 | 485512 | 0 | 0 |
| activeBlock | 179457 | 328884 | 0 | 10 | 0 | 180184 | 138142 |
| activeBlockPareto | 179457 | 328884 | 926 | 10 | 396424 | 180184 | 138142 |
| weightedBlock | 179457 | 328884 | 0 | 10 | 0 | 180184 | 138142 |
| weightedBlockPareto | 179457 | 328884 | 2086 | 9 | 395264 | 180184 | 138142 |
| bound | 133911 | 242748 | 2086 | 9 | 356939 | 0 | 0 |
| blockBound | 119115 | 227952 | 2086 | 9 | 327347 | 72052 | 63250 |

These counters are deterministic. The compile counter counts one scan of each cycle; the loop locating opportunity boundaries performs another linear scan. Witness expansion is excluded from DP counters.

## 4. Synthetic period scaling

The 32 additional deterministic synthetic window families use periods 1,4,16,64, fourteen periods plus one cycle, eight fixtures per period, varied capacities, warm-up, origins and port caps. A feasible always-on service trace is generated first, then each assigned unit receives a deterministic window containing its original service time. Each case is solved with all four cycle/block and Pareto/no-Pareto combinations. All 128 objective checks pass.

| Period | Cycle transitions (no Pareto) | Block transitions (no Pareto) | Cycle transitions (Pareto) | Block transitions (Pareto) | Block compile cycles |
|---|---:|---:|---:|---:|---:|
| 1 | 1973 | 1973 | 1381 | 1381 | 120 |
| 4 | 2217 | 798 | 1920 | 684 | 456 |
| 16 | 3790 | 372 | 3790 | 372 | 1800 |
| 64 | 17980 | 456 | 17460 | 440 | 7176 |

Run `node joint18i.js --benchmark` for an exploratory elapsed-time comparison using identical fixtures and fixed alternating mode order, one warmup per mode and seven measured repetitions. Each measured sample solves the group of eight fixtures 32 times (256 solves); every batch checks the summed objective against the reference. The timed section excludes window generation, includes production state-map work and block compilation, and runs without witnesses. The separate `joint18i_timing.json` records all observed samples from a V8 isolate with a millisecond wall-clock timer; CPU model, host load, and runtime version were not available. The exact same benchmark routine is committed here; standalone Node execution was not performed.

| Period | Cycle median ms | Block median ms | Cycle Pareto median ms | Block Pareto median ms |
|---:|---:|---:|---:|---:|
| 1 | 38 | 43 | 53 | 60 |
| 4 | 46 | 18 | 95 | 31 |
| 16 | 89 | 18 | 211 | 25 |
| 64 | 438 | 47 | 982 | 57 |

For P=64, the median no-Pareto time falls from 438 ms to 47 ms (9.32x), while the matched Pareto mode falls from 982 ms to 57 ms (17.23x). The no-Pareto block mode is slower at P=1 on this sample, and Pareto adds overhead in every measured block group. Timing fields are host-dependent and deliberately excluded from the deterministic receipt; no end-to-end joint-search timing or memory-byte measurement was performed. The scaling experiment does not establish performance on actual quantum schedules or arbitrary task DAGs.

## 5. Integrated generic search

The 1114 inherited synthetic DAG fixtures retain the independent absolute-start/full bank oracle. Compare eager, lazy prefix, lazy resource, previous cycle-based lazy budget, compressed lazy budget with Pareto, and compressed lazy budget without Pareto. The last two must reproduce the previous lazy budget's initial bound, pop/expansion counts and all recorded certificate snapshots fixture by fixture. All 6684 exact oracle comparisons, 61438 certificate assertions, 4868 incumbent replays and 108 finite-budget checkpoint rerun comparisons pass. There are 64 actual early stops. Search dominance remains disabled.

| Policy | Expansions | Pops | Bank transitions | Production states | Production transitions | Pareto removals | Fenwick steps | Compile cycles | Blocks |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eager | 6539 | 6539 | 289478 | 0 | 0 | 0 | 0 | 0 | 0 |
| lazy_prefix | 6539 | 6543 | 289553 | 0 | 0 | 0 | 0 | 0 | 0 |
| lazy_resource | 6539 | 8598 | 220529 | 0 | 0 | 0 | 0 | 0 | 0 |
| lazy_budget | 6539 | 8564 | 220272 | 113252 | 194776 | 3158 | 325042 | 0 | 0 |
| lazy_block | 6539 | 8564 | 220272 | 89641 | 171165 | 3158 | 274924 | 57274 | 46140 |
| lazy_block_full | 6539 | 8564 | 220272 | 91066 | 174015 | 0 | 0 | 57274 | 46140 |

The exact intermediate bound is unchanged. These counters isolate the cost of computing it. They exclude sorting, allocation, maps and other runtime costs. No universal runtime ordering follows.

## 6. Scope and next gate

The result removes cycle-level work from the generic production-only DP without weakening its optimum. The full holding/disposal bank objective and correlated task placement remain outside the compression theorem. All fixtures are synthetic; no inherited large correction schedule, hardware execution, physical calibration, coherent simulation, Lean proof or independent human review was performed. The inherited CCG-14 coherent suite remains 28/33. A next generic step is to derive period operators for holding/disposal costs, or establish lower envelopes for those costs when the service trace can vary inside a block.
