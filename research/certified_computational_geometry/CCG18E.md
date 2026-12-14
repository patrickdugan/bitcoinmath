# CCG-18E: Exact port-aware Hall redundancy and selective window relaxation

Status: generic deterministic independent-window assignment theorem, exact price-independent trace-language classifier, selective prefix/EDF relaxations, and bounded independent validation. Parent: [CCG-18D](CCG18D.md), commit `500887ed21cb0c1cf96996def6ad69bf26a1b801`. The original generic finite-horizon task and bank contract remains unchanged. No inherited large correction schedule is used.

## 1. Exact minimum service in an interval

Fix integer cycles t,...,T-1, N unit jobs with windows [e_i,l_i] contained in the horizon, and a constant nonnegative integer service cap J. Let Q_u be cumulative service through u, with Q_(t-1)=0 and Q_(T-1)=N. Write L_u=#{i:l_i<=u}, U_u=#{i:e_i<=u}, and L_(t-1)=U_(t-1)=0. The prefix language consists of integer paths satisfying L_u<=Q_u<=U_u and 0<=Q_u-Q_(u-1)<=J.

Tighten the bounds by

    ell_(T-1)=L_(T-1);
    ell_u=max(L_u,ell_(u+1)-J) backwards;
    barU_(t-1)=U_(t-1);
    barU_u=min(U_u,barU_(u-1)+J) forwards.

Both arrays are nondecreasing and have consecutive increments at most J. For the backward array this follows by induction from L being nondecreasing and ell_u=max(L_u,ell_(u+1)-J); for the forward array it follows from U being nondecreasing and its defining minimum. Every prefix path lies between these tightened bounds by repeated application of its increment constraints. Conversely, if ell_u<=barU_u everywhere, both tightened arrays are prefix paths: they lie inside the original bounds, obey the increment cap, and the inequality forces the common initial zero and terminal N. If the arrays cross, the prefix language is empty.

**Interval-minimum theorem.** If the prefix language is nonempty, for every t<=a<=b<T,

    min_prefix (Q_b-Q_(a-1)) = max(0,ell_b-barU_(a-1)).

The right side is a necessary lower bound from monotonicity and the tightened envelopes. To attain it, choose Q_u=barU_u through a-1, then Q_u=max(barU_(a-1),ell_u) thereafter. The second part stays below barU because barU is nondecreasing and dominates ell. It stays above ell, has increments in [0,J], and the join respects the cap since ell_a<=ell_(a-1)+J<=barU_(a-1)+J. It ends at N. Substituting Q_b proves attainment. QED.

Consequently the prefix language equals the independent-window assignment language exactly when the prefix language is empty or all interval Hall inequalities satisfy

    #{i:a<=e_i<=l_i<=b} <= max(0,ell_b-barU_(a-1)).

A failing interval has the explicit prefix-path counterexample just constructed. This is a price-independent equality criterion: when the languages agree, any objective or bank constraint depending only on the count trace has the same optimum under the two languages.

## 2. Strict nesting and compressed endpoint test

Without a binding service cap (J>=N suffices), the tightened bounds equal L and U. Write C for the number of windows wholly contained in [a,b] and K for the number strictly straddling it (e_i<a and l_i>b). Then L_b-U_(a-1)=C-K by partitioning the windows counted on either side. The Hall inequality fails precisely when C>0 and K>0. Therefore:

**Strict nesting corollary.** With no binding port cap, the prefix language equals the matching language iff there is no pair of windows [e,l], [e',l'] with e<e' and l'<l. Equal releases or equal deadlines alone do not cause a gap. Absence of strict nesting is sufficient at any cap, by restricting both languages to the same count traces. Strict nesting can be harmless at a smaller cap; the exact tightened-envelope criterion decides those cases.

For a violating interval, shrink it to the minimum release and maximum deadline among its contained windows. It retains the same contained jobs and has weakly smaller minimum service, since all traces have nonnegative service. Thus it suffices to test a at a release endpoint and b at a deadline endpoint. The implementation constructs the tightened envelopes in O(T-t+N) time, sorts windows to detect strict nesting in O(N log N) time, and for nested families sweeps releases in descending order, adding deadline counts and scanning distinct deadlines in ascending order. With r distinct releases and d distinct deadlines, the total time bound is O(T-t+N log N+r*d), with O(T-t+N) working storage (including envelope arrays). This is an exact trace-language test and does not enumerate the exponential deadline histogram.

## 3. Selective bank relaxations

Retain the CCG-18D exact EDF bank DP and the CCG-18C scalar cumulative prefix bank DP. The first selective mode classifies each paired-window signature once: an empty prefix language returns infinity, a redundant family uses the scalar DP, and a gap invokes EDF. The second selective mode tries a further instance-specific equality certificate on gap signatures. It solves the scalar DP, reconstructs one optimal withdrawal trace from its argmin choices, and checks its assignment by EDF. An infeasible scalar DP proves EDF infeasibility. If the trace is assignable, its scalar optimum is attained in the EDF relaxation, so equality follows from inclusion; otherwise the mode invokes full EDF. An unassignable chosen minimizer does not prove a strict cost gap, because a different tied minimizer may be assignable. The fallback is exact in that case too.

All selected modes thus return the same independent-window bank optimum as unconditional EDF. Adding the same area lower bound retains admissibility and the CCG-18C global certificate. Structural and EDF memoization retain paired-window signatures; scalar memoization uses only the marginal cumulative envelopes. The implementation stores a scalar DP argmin choice even in the prefix baseline for matched work counting; the baseline does not reconstruct a trace. The choice storage is extra relative to the original CCG-18D scalar cost-only implementation.

## 4. Exhaustive independent validation

Run `node joint18e.js > regenerated18e.json`, then `cmp joint18e_receipt.json regenerated18e.json` (Node 18+, no dependencies). The source ran in V8 in this session; standalone Node was not invoked.

The independent window suite enumerates all 1001 multisets of at most four windows on four cycles, and all integer count words with total equal to the number of jobs. It checks the classifier for five caps (0 through 4), using exhaustive labeled-job backtracking as its assignment oracle. All 5005 exact language classifications pass: 1450 empty, 2707 redundant nonempty, and 848 nonredundant. For every nonempty case and all ten intervals, 35550 independently enumerated minimum-service values match the formula. Every one of 848 constructed gap paths passes the prefix test and fails matching. All 1001 unbounded nesting checks and 9 translated-origin checks pass. There are 192 nested but redundant nonempty cap-specific cases. The receipt includes an explicit port-redundant nested family and a finite equal-cost nested example.

The independent bank suite exhausts activation/disposal histories for each fixed trace under three bank profiles and two initial inventory/age configurations. All 24024 comparisons across four modes pass (1537 finite and 4469 infeasible reference EDF bank problems). The baseline is compared against the exhaustive prefix optimum; the other modes against the exhaustive assignable optimum.

| Mode | DP states | Bank transitions | Queue successors | Prefix calls | EDF calls | Empty skips | Redundant skips | Infeasible prefix skips | Witness skips | Fallbacks | Endpoint checks | Trace steps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| envelope | 41480 | 85995 | 0 | 6006 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| edf | 41293 | 81594 | 54360 | 0 | 6006 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| selective | 38401 | 79481 | 13718 | 3948 | 1086 | 972 | 3948 | 0 | 0 | 1086 | 3878 | 0 |
| selective_witness | 39249 | 84917 | 808 | 5034 | 40 | 972 | 3948 | 722 | 324 | 40 | 3878 | 1456 |

## 5. Integrated calendar search

The matched experiment retains all 1090 CCG-18D synthetic joint fixtures, including the designed finite-gap and infeasibility examples. It adapts the pinned search source to four bound modes and retains the independent absolute-start/fixed-trace factory oracle. All 4360 optimum comparisons pass (783 feasible, 307 infeasible); 16030 optimality-interval snapshots and 3132 incumbent replays pass. Both selective modes reproduce the unconditional EDF initial bound, expansion count, and all recorded certificate snapshots fixture by fixture. Dominance is disabled in all four modes.

| Mode | Expanded | Generated | Peak live queue | DP states | Bank transitions | Queue successors | Prefix calls | EDF calls | Empty skips | Redundant skips | Infeasible prefix skips | Witness skips | Fallbacks | Endpoint checks | Trace steps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| envelope | 5972 | 27723 | 80 | 101006 | 255035 | 0 | 18010 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| edf | 5966 | 27682 | 80 | 100953 | 254723 | 135813 | 0 | 17991 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| selective | 5966 | 27682 | 80 | 100761 | 254696 | 2057 | 17698 | 88 | 205 | 17698 | 0 | 0 | 88 | 140 | 0 |
| selective_witness | 5966 | 27682 | 80 | 100790 | 254882 | 34 | 17786 | 4 | 205 | 17698 | 3 | 81 | 4 | 140 | 366 |

Calls count bound-cache misses which reach the bank computation; structural classifications count distinct paired signatures, and DP work counts memo misses. The counters include the initial bound evaluation. The source also records nesting, assignment, and classification work. These are deterministic work counts, not elapsed time or memory-byte measurements. An optimal trace witness can cost more than an immediate EDF call on some signatures, and structural classification also has overhead. No runtime ranking is claimed from these counters alone.

## 6. Boundary

The exact redundancy theorem resolves the independent-window trace-language question; equality of bank optima may also occur on nonredundant families for particular prices and bank states. The witness rule gives a sufficient, instance-specific equality test. Joint task precedence and width correlations remain relaxed. The experiment uses only generic small deterministic task DAGs; no full-size inherited correction schedule, physical calibration, hardware execution, coherent simulation, Lean proof, or independent human review was performed. The inherited CCG-14 coherent suite remains 28/33. The next generic scheduling gate is profiling the scalar/EDF implementation on larger synthetic window families and studying whether an online bound-refinement policy can avoid costly checks while retaining valid anytime certificates.
