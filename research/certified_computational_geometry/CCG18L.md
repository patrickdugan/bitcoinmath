# CCG-18L: Closeout and repository audit

Audited research head: `5af0307b5f3400dd87b4bd74a2002a724609c0bc`. Comparison base: `e66a17a019afe5dfe59047da033f276005e73301` (main). This closeout freezes the generic scheduling direction after CCG-18K. Draft PR #2 remains draft. The upstream Lean packages and separate BM-02 lane are unchanged.

## Disposition and what to retain

The core result is an exact sequence of generic deterministic scheduling reductions under explicit contracts. CCG-17 resolves its finite correction-stage phase registry; it does not establish unrestricted joint optimality. CCG-18A–K then establishes the generic finite-horizon calendar model, safe label dominance, admissible certified search, exact independent-window assignment and selective relaxation, resource feasibility, priced production, full-cost period operators, and normalized persistent suffix reuse.

For follow-up users, the preferred small-grid implementations are the original linear resource lower bound (18G), selective exact independent-window relaxation (18E), and shared full-cost scalar backend (18K). Exact weighted production (18H/I) and same-age Pareto pruning remain reference methods, not default search requirements. Unconditional EDF, expensive production-budget refinement, and extra dominance scans supplied little additional search benefit on the matched small fixtures. Preserve these negative results. The shared cache is exact but unbounded. No new unregistered heuristic variants are planned for this lane.

| Stage | Result and scope |
|---|---|
| 01–07 | Restricted algebraic/coherent communication and fidelity manuscripts; separate models and assumptions. |
| 08–13 | Logical compiler variants and finite resource accounting; archived regression/sweep receipts. |
| 14/14A | Finite inventory and scratch lifetime analysis; exact fixed-demand production recurrence; coherent regression partial. |
| 15–17 | Fixed-demand startup/disposal and fixed-order retiming, with finite registry qualifications. |
| 18A–C | Generic exact joint calendar oracle, dominance and certified admissible search. |
| 18D–E | Exact independent-window Hall/EDF relaxation and exact redundancy/optimal-trace selection. |
| 18F–G | Lazy refinement and linear resource feasibility/cost certificates. |
| 18H–I | Exact activation-budget/production objective and opportunity compression. |
| 18J–K | Full-cost block kernel, selective integration and normalized suffix reuse. |
| 18L | Reproduction manifest, audited inventory, closeout. |

## Final matched results (18K)

The independent oracle validates all 7798 joint-search mode/fixture pairs (1114 synthetic fixtures, 807 feasible and 307 infeasible), 68340 certificate assertions, 5681 incumbent replays and 126 budgeted rerun checkpoints. The full bank study validates 180180 solver/oracle comparisons across 45045 cases, 18156 interval checks and 54036 full bank witness replays. A separate 2880-query suffix probe compares two reference backends, replays 1987 finite witnesses and verifies 2880 reverse-order comparisons.

| Resource-lazy scalar backend | Cycle | Local full-cost blocks | Shared normalized suffixes |
|---|---:|---:|---:|
| Search expansions | 6539 | 6539 | 6539 |
| Queue pops | 8598 | 8598 | 8598 |
| Main bank/block transitions | 220529 | 111159 | 44294 |
| Extra stock-min fills | 0 | 72861 | 28577 |
| Shared-state memo hits | 0 | 0 | 9610 |
| Exploratory integrated median ms | 895 | 1017 | 855 |

The operation types differ across backends. The shared model-local cache preserves the exact bound and all recorded search intervals; it reduces the local block main transition count by about 60.2%. In the observed small-grid timing, eager/shared was fastest (802 ms). The V8 timings are host-dependent, with no peak-memory measurements. CCG-18J's larger-period kernel speedup is distinct from integrated search.

## Repository audit findings

The complete recursive Git trees at the audited research head and main base were compared by path, mode and blob SHA. They contain 2008 versus 1852 files; exactly 156 paths were added, with zero modifications or deletions and zero paths outside this lane. The list agrees with all 156 PR-changed paths. The lane is about 6.06 MB (decimal), comprising 30 Markdown, 37 JavaScript and 89 JSON files. The repository has 967 Lean files, 15 pinned Lean toolchain files and 15 Lake package manifests, but no GitHub workflow files. No AGENTS.md exists in the audited tree; the three applicable paths returned 404. The root proof guide explains that deliberate Challenge theorem stubs are distinct from audited Solution declarations.

All 37 pre-closeout lane JavaScript files parsed in V8; all 56 literal relative require occurrences resolve in the pinned tree. Relative Markdown link targets in the four root control documents and all 30 lane Markdown documents were checked against the tree (127 occurrences, zero missing). This is a path audit, not anchor or external-link validation. The lane README previously stopped at CCG-17; the closeout fixes the missing A–K navigation and adds a reproduction entry point.

All eleven CCG-18A–K source/receipt pairs were fetched at the audited head, evaluated in the available V8 isolate using their deterministic entry function, and compared byte for byte with the committed receipt. The manifest pins each source and receipt by Git blob ID and byte length. The older 01–17 scripts were syntax-checked and their archived handoff status reviewed where applicable; their full experiments were not rerun during this closeout. No independent mathematical re-review of every earlier manuscript or Lean proof was performed. This is a repository-tree, documentation, lane syntax and deterministic-receipt audit, not a full security, dependency, secret or licensing audit of the monorepo.

The standalone Node runtime is v22.16.0 in the local container; direct git retrieval failed with exit 128, `Could not resolve host: github.com`. Lean and Lake are absent. The new offline `verify18.js` was executed locally against a synthetic one-stage manifest: normal replay, hash-only and static checks passed, and a tampered receipt was rejected. Its committed blob is identical to the tested harness. Actual checkout-based Node replay of the real suites remains unverified; V8 remote receipt replay is complete. There is no CI workflow to assert a passing CI run. The verifier can additionally check every lane JS/JSON file in a real checkout.

## Reproduction

From this directory in a trusted checkout with Node 18+:

    node verify18.js
    node verify18.js --hash-only --static

The first command checks the pinned files and executes the eleven deterministic receipt suites in separate processes with finite timeouts. The second verifies blobs and statically checks all lane JS/JSON files without running the suites. See [manifest](ccg18_manifest.json), [machine-readable audit](repo_audit18l.json), and [18K timing](joint18k_timing.json). Timing samples are separate from deterministic receipts.

## Explicit open gates

| Gate | Status | Evidence needed before promotion |
|---|---|---|
| CCG-14 coherent regression | PARTIAL 28/33 | Archived outstanding cases 4–8; prior case 4 timed out. No new coherent run here. |
| Unrestricted inherited correction schedule | OPEN | Separate application-specific model mapping and complete legal schedule/ledger checks; no extrapolation from synthetic calendars. |
| Lean certification and independent proof review | OPEN | Independent proof review and kernel-checked statements with explicit assumptions. |
| Reproduction on standalone Node / CI | OPEN | Run the new verifier in a full checkout; enable scoped CI only if desired. |
| Physical resource and hardware claims | UNTESTED | Validated cost/noise/layout contract and independent physical measurements. |
| Larger-model engineering | UNQUALIFIED | Checked integer arithmetic or big-integer bounds, eligibility enumeration beyond JS 32-bit masks, recursion-depth limits, bounded cache memory and checkpoint serialization. |
| Anytime nonzero gap | OPEN | Bounded execution with a finite incumbent strictly above the certified lower bound; earlier small grid did not show one. |

The CCG lane is research-complete at its stated generic level. The outstanding gates are intentionally retained rather than described as passes. No unrestricted joint, hardware, cryptographic-security or Lean theorem conclusion follows from this audit.
