# CCG-18F: Certified lazy refinement of generic calendar lower bounds

Status: finite-horizon generic deterministic task-calendar theorem, four matched search policies, exhaustive small reference comparisons, and actual bounded-stop reruns. Parent: [CCG-18E](CCG18E.md), commit `060a1486266eb3102c03966b8ec16442567c8f38`. The task DAG, fixed terminal horizon, nonnegative costs, deterministic reserved intervals and periodic bank contract remain those of CCG-18A. The experiments are exclusively synthetic generic task calendars.

## 1. Ordered lower bounds

For a reachable state s=(t,z,x,a), retain the three prior admissible bounds:

    h0(s) = area + production-count lower bound,
    h1(s) = area + scalar prefix-envelope bank optimum,
    h2(s) = area + exact independent-window bank optimum.

The area term includes its nonnegative unit price. The production-count bound includes necessary warm-up opportunities and at least one startup when initially cold and a batch is necessary. CCG-18C/D prove h0 <= h1 <= h2 <= remaining joint optimum, using infinity for impossibility. CCG-18E obtains h2 via the port-aware classifier and an optimal scalar-trace assignment witness, with the exact deadline-histogram DP as fallback. These are lower bounds on the joint objective, including when some independently admissible windows cannot coexist in a legal task schedule.

Four policies use these levels:

- eager: evaluate h2 at insertion and expand a minimum-key label.
- lazy_prefix: evaluate h1 at insertion and refine to h2 only when popped.
- lazy_count: evaluate h0 at insertion and refine directly to h2 only when popped.
- lazy_three: evaluate h0 at insertion, then h1, then h2 when the label reaches the head.

The bound cache uses the exact calendar state and records levels separately. All levels share appropriate scalar, paired-window and structural caches. The two lazy-count policies pay for geometry and cheap counting at insertion; the prefix policy may compute its scalar value for a label that never expands. All policies refine to h2 before expanding. Exact duplicate filtering compares paid costs only. A strictly cheaper arrival can reopen an expanded state. Dominance is disabled in the matched tests to isolate the refinement policy.

## 2. Lazy certificate theorem

An OPEN label carries paid cost g and a bound-level index i. Its key is f=g+h_i(s). A refinement replaces i by a higher level and increases the key weakly. If the key becomes infinite, the label is infeasible; if it reaches the incumbent cost U, it cannot improve the incumbent. Otherwise it remains live. If its key increases it is reinserted into the queue with its original tie-break identifier. An unchanged key remains a minimum and can refine in place. A label is put in CLOSED only after it is fully refined and its exact successors are generated.

**Theorem.** After each complete refinement or expansion,

    min(U, min_OPEN (g+h_i)) <= C* <= U,

where min(empty)=infinity and U is the cost of a feasible attaining schedule, or infinity if none has been found. Taking the maximum of all previously certified lower bounds is also valid.

Proof: the proof of the CCG-18C global certificate needs only admissibility of the key assigned to each live label. A refinement leaves the exact underlying continuation set and paid cost unchanged. Increasing the key by an admissible bound preserves the inequality for every feasible continuation. An infinite bound or a key at least U justifies removal by infeasibility or incumbent comparison. A finite retained refinement preserves the represented continuation in OPEN. Exact duplicate replacement, reopening, successor generation and incumbent replay obey the prior certificate argument. Thus after every operation, either the incumbent has attained the optimum or an optimal continuation remains represented by a live label with a key at most C*. Each certified lower bound is individually at most C*, so its historical maximum is at most C*. QED.

The finite graph has a finite number of histories and nonnegative integer costs; an exact-state reopening requires a strict paid-cost decrease, and each inserted label can refine only finitely many times. Full search therefore terminates. When OPEN is exhausted or its minimum key reaches U, the optimum is certified. If no incumbent exists and OPEN is exhausted, infeasibility is certified. This proof also permits interruption at a completed operation, before remaining labels have received stronger bounds. It does not require heuristic consistency or equal expansion order between policies.

## 3. Work accounting and budget protocol

Count live label pops, task-calendar expansions, label insertions, cache misses for each bound level, bank DP states/transitions, EDF queue operations, refinements, requeues, and live unrefined labels when the search stops. The heap preserves its stable tie-break order after a refinement; stale entries from exact duplicate replacement are excluded from the live frontier. The matched search checks the raw lower bound and historical maximum against an independent exact optimum after every completed pop, as well as at initialization and termination. The exact optimum is used only as a test assertion, never in the search policy or pruning decision.

The deterministic fixture grid retains all 1090 CCG-18E fixtures and adds 16 six-task and eight seven-task fixtures with two or more generic dependency chains, horizons nine and ten, two inherited illustrative bank profiles, and alternate demand and width settings. These are small finite tests, not application-scale workloads. An independent oracle enumerates absolute start vectors, checks actual reserved widths and precedence, and exhausts factory activation/disposal histories for each distinct legal demand trace. It does not use heuristic stages or the best-first queue.

There are also independent finite-budget reruns at one, four and sixteen live pops for each policy on six selected fixtures. Each rerun starts from the initial state and really stops at the specified limit (or at earlier certification); its final interval and expanded count must equal the corresponding recorded checkpoint of the complete run. This tests the interruption contract; it does not serialize or resume a live queue. Matched operation totals exclude these bounded reruns. Certificate and incumbent-replay assertion totals include them.

## 4. Results

| Policy | Expanded | Generated | Live pops | Peak live | Refinement steps | Requeues | Unrefined at termination (sum) | h0 misses | h1 misses | h2 misses | Bank DP states | Bank transitions | EDF calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eager | 6539 | 30503 | 6539 | 196 | 0 | 0 | 0 | 0 | 0 | 25736 | 112300 | 289478 | 4 |
| lazy_prefix | 6539 | 30503 | 6543 | 196 | 6540 | 3 | 10948 | 0 | 25736 | 6540 | 112452 | 289553 | 4 |
| lazy_count | 6539 | 30503 | 11501 | 207 | 8841 | 4471 | 9475 | 25736 | 0 | 8802 | 92037 | 228898 | 4 |
| lazy_three | 6539 | 30503 | 11501 | 207 | 15381 | 4471 | 11277 | 25736 | 8802 | 6540 | 92131 | 228959 | 4 |

The aggregate compares 1114 exact fixtures (807 feasible and 307 infeasible) in four modes, 4456 full search comparisons. All 45464 raw/historical interval checks and 3246 incumbent replays pass, including the budgeted reruns. All 72 budget-checkpoint comparisons pass; 42 actually stop before full certification. The receipt includes the selected examples and detailed counters for stale pops, discarded unrefined labels, infinite refinements and cache work. A level-two miss is a strong-bound request, which may use the scalar DP, structural certificate or EDF fallback internally. DP states/transitions measure memo misses, not time. Unrefined at termination counts live labels across fixtures, not bytes. Refined queue keys need not lead to fewer expansions; this experiment isolates the tradeoff between deferred bound evaluation and extra queue work.

## 5. Reproduction and scope

Run `node joint18f.js > regenerated18f.json` and `cmp joint18f_receipt.json regenerated18f.json` (Node 18+, no dependencies). The source embeds the pinned parent's generic calendar and selective bank routines, with the lazy refinement search and extra fixtures. This session executes it in V8; standalone Node has not been invoked. The retained receipt excludes timing fields to permit deterministic replay. No elapsed-time or memory-byte performance claim is made, and no policy is assumed to win uniformly. Full-size inherited correction schedules, coherent simulation, hardware, physical calibration, Lean formalization and independent human review remain outside this stage. The inherited coherent suite remains 28/33. A next generic gate is to profile the policies with larger synthetic calendars and investigate when cheap admissible bounds can be strengthened with low-dimensional resource constraints without computing a full calendar relaxation.
