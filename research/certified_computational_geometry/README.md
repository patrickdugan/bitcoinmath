# Certified Computational Geometry

This research lane studies provable resource trade-offs for generic
computational tasks, connecting existing formal arithmetic and
classical circuit geometry to explicit hybrid quantum interfaces.

Start with [CCG-01](CCG01.md), the first algebraic and coherent
communication-cut result, and its exact reproducibility receipt.

The BitcoinMath and Hybrid Notebook models have different assumptions.
Every transfer must state its domain, input/output interface and resource
accounting. We do not infer cryptographic hardness or hardware scaling
from a restricted circuit or communication bound.

BM-02 is maintained on its independent branch; this study does not
modify those sources or any upstream Lean theorem.

## CCG-02

[Linear slice floor and two-input coherent communication](CCG02.md)

Reproduce from this directory with Node.js 18+:

```sh
node frontier02.js > regenerated02.json
cmp frontier02_receipt.json regenerated02.json
```

The structured and sampled finite checks complement the exhaustive n<=2 enumeration of CCG-01. The arbitrary-n proofs remain manuscripts pending independent review and Lean formalization.

## CCG-03

[Exact coherent oracle cost, fidelity and adjacent lattice frontiers](CCG03.md)

The Fourier support bound is tight for the two-input oracle; the manuscript also classifies equality spaces for the codimension lower bound. Reproduce with `node frontier03.js > regenerated03.json` and `cmp frontier03_receipt.json regenerated03.json`. Mathematical proofs await independent review and Lean verification.

## CCG-04

[Exact clean-oracle fidelity and rounded radical dimension](CCG04.md)

The clean-isometry fidelity frontier is an exact finite linear program, with a matching coherent protocol. The radical and linear quotient extrema are known at every codimension. Reproduce using `clean04.js`, `radical04.js`, and their JSON receipts. The manuscript includes the resource-contract boundaries and remaining open problems.

## CCG-05

[Full frequency support and regularized clean communication](CCG05.md)

The invertible-field-family argument proves full support below the first lattice codimension and in the active quotient near lattice extremizers. The clean-oracle regularization has a maximum-mixture-entropy threshold, an exact asymptotic expected-budget rate, and a closed scalar block formula. Reproduce with `node frontier05.js > regenerated05.json` and `cmp frontier05_receipt.json regenerated05.json`. Proofs await independent review and Lean verification.

## CCG-06

[Exact reliability and strong-converse exponents](CCG06.md)

The repeated clean-isometry LP admits an exact type reduction and explicit polynomial-factor finite bounds. Its success and error exponent laws are single-letter optimizations of maximum mixture Renyi entropies. Reproduce with `node types06.js > regenerated06.json` and `cmp types06_receipt.json regenerated06.json`. Proofs await independent review and Lean verification.

## CCG-07

[Constructive scalar block protocols and charged local resources](CCG07.md)

The optimal scalar block fidelity can be attained by cyclic intervals in one frequency shell, with coherent count-based preparation and reversible lexicographic coding. The manuscript charges quantum messages, consumed EPR pairs, classical bits and polynomial local gate/workspace bounds. A full-shell variant removes the offset message at a bounded quantum-budget overhead. Reproduce with `node implementation07.js > regenerated07.json` and `cmp implementation07_receipt.json regenerated07.json`. No compiled quantum circuit or hardware run is claimed.

## CCG-08

[Executable reversible circuits and charged-link break-even](CCG08.md)

`compiler08.js` emits elementary logical gate IR for two deterministic full-ball implementations and a direct exact control. The default invocation runs exhaustive small encoder tests, small coherent statevector simulations, precision diagnostics and streaming gate/depth/width counts. `--emit 2 2 1` emits the selected-word example. The first optimized compiler saves communication but has much larger local costs than direct evaluation. See the manuscript and receipt for the explicit accounting assumptions and remaining gaps.

## CCG-09

[Coherent sparse packets, reversible sorting and block-size trade-offs](CCG09.md)

`compiler09.js` trades a few additional link qubits for a much simpler reversible mask/packet sorter and input-independent Fourier preparation. It compiles four routing/preparation variants and uses an exact equal-block budget DP, with separate parallel and sequential resource charges. The CCG-08 baseline remains reproducible. Run `node compiler09.js` and compare `compiler09_receipt.json`; `--emit 2 2 1` emits the small sample. The results are logical IR counts and finite regressions, not hardware timing.

## CCG-10

[Rotation-free discrete circuits, shared magic supply and network feasibility](CCG10.md)

`compiler10.js` emits Clifford+T circuits for heralded mask preparation with bounded retries, paired relative-phase routing and fused correction. The receipt charges logical magic supply, link and reserved memory contracts. `network10_frontier.js` certifies the integer latency/fidelity intersections under those assumed parameters. Run both scripts and compare their committed receipts. The positive and negative intervals are conditional model results, not hardware estimates.

## CCG-11

[Stable count-driven compaction and measurement-assisted phase cleanup](CCG11.md)

`compiler11.js` replaces bitonic data routing with stable mask-count compaction, erases clean Boolean ANDs by measured phase correction, and computes Bob's correction from selected prefix indices. A streaming variant reuses its decoder workspace. The matched discrete comparison includes a strengthened four-T exact control and exact conditional link/fidelity intervals for the old bitonic and new variants. Run `node compiler11.js` and compare `compiler11_receipt.json`; `--emit 2 2 1 prefix` and `--emit 2 3 2 stream` generate the archived small circuits. These are logical circuit and assumed-network results, not hardware timing or formal kernel verification.

## CCG-12

[Recorded Fredkin routing with bounded toggle-log workspace](CCG12.md)

`compiler12.js` computes an exact four-T recorded controlled swap and replaces its inverse by measured Clifford feedback. Partial recording and bit-lane grouping give a tunable per-party log cap. The default run checks small coherent channels and compares 60 registered resource configurations under matched supply/width/error contracts. Run `node compiler12.js` and compare `compiler12_receipt.json`; `--emit 2 3 2 2 2 stream` produces the archived example. The CCG-11 default remains reproducible. Counts and intervals are conditional logical circuit results, with no hardware or Lean certification.

## CCG-13

[Dependency-aware recorded routing and coherent control fanout](CCG13.md)

`compiler13.js` implements a one-CZ measured Fredkin inverse, public DAG-based log placement, bounded coherent fanout, and dependency-preserving gate reordering. It compares 114 registered circuits and matched earlier controls under two magic-supply caps, with explicit width and conditional fidelity budgets. The monolithic run was split into eleven bounded receipt shards; see CCG13.md for commands and `aggregate13.js` for deterministic consolidation. No physical hardware or Lean verification is claimed.

## CCG-14 and CCG-14A

[Finite magic inventory and clean scratch lifetimes](CCG14.md) · [Minimum production for fixed demand](CCG14A.md)

CCG-14 completes 224 registered schedule rows; 28 of 33 planned coherent fixtures pass, with five outstanding due to execution limits. CCG-14A proves the fixed-demand reserve recurrence and full-batch count optimality, checks the independent finite-state oracle, and replays two actual magic-injection traces. See `handoff14.json` for the matched audits and explicit partial-test status. No physical hardware performance claim is made.

## CCG-15

[Startup-aware magic production and finite schedule selection](CCG15.md)

`activation15.js` solves fixed-demand warm-up/startup/holding/overflow control exactly using a checkpointed Bellman DP. Ten inherited chronological traces, four price profiles and two registered delay options yield explicit activation/latency/width trade-offs. `aggregate15.js` audits the per-size ledgers and finite selections; `idle15.js` reproduces the long-idle inventory diagnostic. See `handoff15.json` for scope and counts. No new coherent or physical hardware certification is claimed.

## CCG-16

[Optimal voluntary inventory disposal and correction-barrier phase rigidity](CCG16.md)

`disposal16.js` extends startup-aware fixed-demand scheduling with exact voluntary-disposal optimization using suffix minima. It retains linear work per state layer, matches an independent cyclewise DP, and prices disposal on two inherited correction schedules. `audit16.js` rechecks the saved ledgers, exact integer price thresholds and infeasibility certificates for three nonzero correction-stage shifts in each trace. See `disposal16_summary.json` for the matched results. No global gate-scheduling optimum or physical energy claim is made.

## CCG-17

[Fixed magic-order scheduling and correction-stage retiming](CCG17.md)

`retime17.js` derives earliest gate schedules for prescribed magic orders, then checks matched correction-phase changes with the inherited finite-bank, clean-scratch and exact disposal solvers. All previously blocked positive phases are feasible with individual retiming and unchanged original-order completion times. The finite timing registry is distinct from unrestricted joint cost optimization. See `handoff17.json` and the two full retiming receipts. No hardware or new coherent verification is claimed.


## CCG-18: generic joint calendar scheduling (closed)

The CCG-18 sequence is complete at the generic deterministic synthetic-calendar level. The earlier concrete correction registry is unchanged. For the scope, negative results and open gates, read [CCG-18L closeout and repository audit](CCG18L.md).

| Stage | Research result |
|---|---|
| [CCG-18A](CCG18A.md) | Exact calendar state and deliberate-wait counterexamples |
| [CCG-18B](CCG18B.md) | Certified surplus and progress dominance |
| [CCG-18C](CCG18C.md) | Window-envelope certified best-first search |
| [CCG-18D](CCG18D.md) | Exact Hall/EDF independent-window relaxation |
| [CCG-18E](CCG18E.md) | Port-aware redundancy and selective relaxation |
| [CCG-18F](CCG18F.md) | Lazy lower-bound refinement |
| [CCG-18G](CCG18G.md) | Linear-time resource feasibility and holding lower bound |
| [CCG-18H](CCG18H.md) | Exact activation budgets and priced production |
| [CCG-18I](CCG18I.md) | Production-opportunity compression |
| [CCG-18J](CCG18J.md) | Exact full-cost block operator and stock prefix minima |
| [CCG-18K](CCG18K.md) | Integrated full-cost backend and shared normalized suffixes |
| [CCG-18L](CCG18L.md) | Closeout and repository audit |

Run `node verify18.js` to replay the eleven deterministic A–K receipts from the [pinned manifest](ccg18_manifest.json), or `node verify18.js --hash-only --static` for blob and static checks. The closeout's remote V8 replay is 11/11; standalone Node on an actual checkout remains unverified. The CCG manuscripts are research proofs, not kernel-verified Lean exports. The CCG-14 coherent regression remains 28/33, and unrestricted inherited joint scheduling and physical validation remain open.
