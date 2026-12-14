# CCG-18K: Exact bank integration and persistent normalized suffix reuse

Parent: [CCG-18J](CCG18J.md), commit `95e0421c68225e12c959a0336cef30bca4fe0f26`. This closes the integration question for the synthetic CCG-18 calendar model. The separate CCG-17 application experiment is unchanged.

## Suffix equivalence

At a bank block boundary let N be the terminal cumulative demand. Translate cumulative state and all future envelopes by the same offset: q_bar=q-N, L_bar=L-N, U_bar=U-N. Terminal demand becomes zero. Let a suffix descriptor be the ordered sequence of remaining blocks, each containing its production-opportunity bit, length, and complete normalized lower and upper envelopes. For a fixed model (capacity, batch, warm threshold, ports and all cost prices), the continuation optimum depends only on this suffix descriptor, q_bar, inventory x and warm age a.

Proof: translate every cumulative service in an admissible continuation by -N. This preserves every withdrawal increment and the lower/upper inequalities. Each future production opportunity and warm-age change is fixed by its block bit and chosen action. All overflow, disposal and holding costs depend on stock and withdrawals, not on absolute cumulative count. Terminal zero in translated coordinates is exactly terminal N in original coordinates. This is a cost-preserving bijection between continuations with matching suffix/state. CCG-18J's endpoint-conditioned path and area formula are translation invariant, since the holding correction sums p-Q_j. Hence the factored recurrence, attaining choices and stock-prefix minima may be reused under exact identity.

The implementation interns each exact normalized block by its opportunity bit and both arrays, using full string keys; a suffix is interned by its block ID and tail ID. It shares compiled holding corrections by block ID and future values by suffix ID and translated (q,x,a). Each query root retains N. The cache is local to one immutable model; prices, capacity, ports and warm-up rules cannot vary in it. Absolute origins may differ when the remaining opportunity bits and block lengths agree. No probabilistic hashing or equality based solely on total demand is used. Cache growth is unbounded within a solver instance.

## Integration

CCG-18E's selective independent-window bound accepts a scalar backend: the original cycle DP, local factored block DP from 18J, or normalized shared suffix DP. Hall classification and EDF fallback retain complete paired-window signatures. A scalar optimal trace must pass exact assignment before it certifies the stronger relaxation. Alternative tied prefix witnesses may invoke different fallback work, but the bound is unchanged. The 18F/G lazy search, exact-state merging and incumbent checks are preserved. Search dominance is disabled in the matched comparisons.

## Independent checks

Run `node joint18k.js > regenerated18k.json` and `cmp joint18k_receipt.json regenerated18k.json` (Node 18+). This session used V8. The 18J independent full-history oracle is retained on 45045 bank cases across 45 configurations. The shared solver is compared against that oracle, not merely against its parent. All 180180 comparisons (four modes per case), 18156 endpoint-shape comparisons and 54036 full cycle ledger replays pass. Shared caches persist across window multisets within each configuration. The separate cross-origin probe uses three immutable models, horizon nine, origins 0 through 9, generated window families, and three initial stock/age states. All 2880 queries match cycle and local block costs (5760 comparisons); 1987 finite words pass the cycle ledger, and 2880 reverse-query-order checks preserve the optimum. Empty suffixes are included.

## Matched search

The 1114 inherited synthetic task-DAG fixtures retain the independent absolute-start and full bank history oracle. For each of eager and resource-lazy search, all three scalar backends produce identical initial bounds, expansion and pop counts, and recorded certificate snapshots fixture by fixture. An additional lazy-prefix policy uses the shared backend. All 7798 oracle comparisons, 68340 certificate assertions, 5681 incumbent replays and 126 bounded rerun checkpoint comparisons pass. There are 73 actual early stops. No finite positive incumbent gap occurs. The oracle is used only for assertions.

| Mode | Expanded | Pops | Cycle/EDF states | Block states | Main block transitions | Stock-min steps | Block compile cycles | Shared suffix hits | Shared state hits | Zero-miss queries | EDF calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eager_cycle | 6539 | 6539 | 112300 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| eager_local | 6539 | 6539 | 41 | 78182 | 147589 | 91001 | 25720 | 0 | 0 | 0 | 4 |
| eager_shared | 6539 | 6539 | 41 | 27134 | 50467 | 30653 | 8098 | 11202 | 20118 | 11092 | 4 |
| lazy_cycle | 6539 | 8598 | 87623 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| lazy_local | 6539 | 8598 | 41 | 58879 | 111159 | 72861 | 22313 | 0 | 0 | 0 | 4 |
| lazy_shared | 6539 | 8598 | 41 | 22798 | 44294 | 28577 | 7311 | 9396 | 9610 | 3445 | 4 |
| lazy_prefix_shared | 6539 | 6543 | 41 | 27214 | 50485 | 30659 | 8124 | 11283 | 26684 | 17650 | 4 |

Cycle/EDF counts include fallback work. State hits include intra-query recursion; a zero-miss query can reuse a root/suffix or be an empty terminal. Compile counts exclude shape-key construction on hits, slicing and maps. The optional `--timing` flag sums millisecond timings for full matched search calls, excluding reference oracle and bounded reruns. Timings are separate from deterministic receipts and host-specific.

## Disposition

The full scalar-prefix kernel, normalized suffix reuse and independent-window selection are exact for the stated generic integer contract. Full joint search retains exponential task dependence; the unbounded cache is a potential memory tradeoff. The experiments are synthetic. No full-size inherited correction run, physical calibration, hardware, coherent execution, Lean formalization or independent human review was performed. CCG-14 coherent status remains 28/33. Consolidate the lane and explicitly register the remaining gaps rather than adding unbounded heuristic variants.


## Exploratory integrated timing

The separate [timing samples](joint18k_timing.json) contain three warmed full-grid repetitions of summed search-call millisecond times. Reference oracle and bounded reruns are excluded, but search assertion/replay work is included. The mode order is fixed; CPU details, V8 version and host load were unavailable. The medians in milliseconds are:

| Mode | Median ms |
|---|---:|
| eager_cycle | 909 |
| eager_local | 1052 |
| eager_shared | 802 |
| lazy_cycle | 895 |
| lazy_local | 1017 |
| lazy_shared | 855 |
| lazy_prefix_shared | 830 |

The shared backend reduces resource-lazy main block transitions from 111159 to 44294 relative to local blocks, and the measured median from 1017 to 855 ms. The original resource-lazy cycle median is 895 ms; the shared eager median is lowest on this small grid (802 ms). Local blocks alone are slower than cycle DP in this integrated workload despite kernel gains at larger periods. These are exploratory observations, not a universal speedup claim or a memory measurement.
