# CCG-09: Coherent sparse packets, reversible sorting, and block-size trade-offs

Status: executable logical-gate IR, exact Boolean regressions, small floating-point
coherent statevector tests, and counted abstract resources. Lean verification,
independent proof review, discrete fault-tolerant synthesis and hardware execution
remain outstanding.

This study continues CCG-08 on generic scalar inner products. It intentionally
spends a few extra communication qubits compared with the optimal enumerative
code to eliminate its expensive wide rank/unrank arithmetic. The result is an
explicit speed/space/communication trade-off, not a claim of a physical speedup.

## 1. Input-independent preparation: a simpler exact fidelity guarantee

Alice holds p_i in F2^r, Bob holds q_i in F2^r, i=1,...,N, and N blank output
qubits. Both inputs and arbitrary reference correlations must be preserved.
The clean target writes z_i=p_i dot q_i into Bob's output.

Use the Fourier basis on that output. The target, before its final Hadamards,
has a uniform F in F2^N and applies the phase

    (-1)^(sum_i F_i (p_i dot q_i)).

For an integer w in [0,N], prepare F uniformly over the Hamming ball

    T_w={F: wt(F)<=w},    A_w=sum_{j<=w} binomial(N,j).

Unlike CCG-07/08, this selection is independent of q. It restricts the Fourier
bits F themselves, rather than the weight of the frequency word (F_i q_i)_i.
For any normalized pure input including any external references, the ideal
Fourier-basis output has mutually orthogonal F blocks of equal squared norm
2^(-N). Its normalized projection onto T_w is exactly the output of the proposed
preparation and restricted phase circuit. Consequently the squared fidelity is

    g_w=A_w/2^N

for **every** input, not just the all-active worst-case fixture. The full-ball
protocol of CCG-08 has the same worst-case guarantee and can have higher fidelity
on some inputs (particularly where q contains zero symbols). The two channels
are different, so their comparison below is at a common worst-case guarantee.

Prepare this state with a unary coherent counter for the used weight j. At
position i, with N-i bits remaining including the current one, the controlled
rotation on the new bit has success probability

    A(N-i-1,w-j-1)/A(N-i,w-j),
    A(t,k)=sum_{a<=k} binomial(t,a).

Counts outside the admissible range are zero as appropriate. Only reachable
counter states need the nonzero-probability rotation. Controlled increments
rotate the one-hot counter; reverse those increments using the unchanged F bits
to clear the counter. Their conditional probabilities telescope to the uniform
distribution on T_w. The w=0 case requires no preparation gates, and w=N uses
Hadamards directly.

A controlled cyclic right rotation of a unary counter can be implemented either
by adjacent controlled swaps or by two reversals of lengths w and w+1.
Each reversal is a set of disjoint swaps. Copy the computational-basis control
into clean ancillas with a CNOT fanout tree, use the copies as Fredkin controls,
and erase the copies by the reverse tree. This operation works coherently on
superpositions; it does not clone arbitrary quantum states. The receipt includes
both preparation schedules.

## 2. Raw mask and packed values

For w>0, send the N-bit mask F and w padded r-bit values. Order the values by
any fixed, deterministic permutation that moves every active mask position
ahead of every inactive one. The same mask determines this permutation at both
laboratories. Copy q values from the first w sorted positions only when their
sorted flags are one, so any unused payload positions remain zero.

The packet length is

    l_packet=N+rw,    w>0;       l_packet=0, w=0.

It is smaller than the direct rN-bit frequency message exactly when
r(N-w)>N (for w>0). It need not match the information-theoretically optimal
enumerative length

    l_enum=ceil(log2 sum_{j<=w} binomial(N,j)(2^r-1)^j).

For example r=8,N=16,w=13 gives 120 packet qubits, 114 enumerative qubits, and
128 direct qubits. The extra six packet qubits buy a much cheaper local circuit.

### Reversible in-place bitonic routing

Pad N to the next power of two P with zero flag/data wires. Use the standard
bitonic compare-exchange network with the final orientation descending in the
flag bits. It contains (P/2) log2(P)(log2(P)+1)/2 comparators, with the trivial
P=1 case interpreted as zero. No stability of equal flags is needed: the
same deterministic sequence on the same mask yields exactly the same permutation.

Each compare-exchange computes its swap decision into a fresh history bit
by a negative-control Toffoli (implemented with X gates). Controlled swaps
then move the flag and its associated r-bit word. A Fredkin is expanded as
CX, CCX, CX. The retained decision is necessary for reversibility: two
unsorted flag inputs can have the same sorted flags. Reversing the entire
gate list restores the flag/data registers and clears the histories.

Bob copies F to the mask part of a blank packet, sorts his existing F and q
registers in place, copies the first w sorted active q words to the payload,
then reverses the sorter. His original registers and every scratch register
are restored except the packet. This avoids an additional full copy of q.

Alice sorts the received mask and her existing p registers in place.
The sorted p positions align with the sorted q payload. Applying CZ to each
of the first w paired r-bit coordinates gives the required phase: unselected
payload words are zero. She reverses the sorter to restore p, the original
packet and all workspace. In particular p may be entangled with a reference;
the reversible permutation is undone before the packet is measured.

There are two sorter variants: one uses a shared decision control serially;
the other temporarily fans it out across the flag and r word swaps. All
fanout ancillas are uncomputed. The fastest version is selected using the
actual emitted ASAP depth, rather than assuming fanout must improve depth.

Finally Alice Hadamard-measures the entire packet and returns l_packet
classical bits m. For each computational basis component of p,q,F the
measurement supplies only phase (-1)^(m dot packet(q,F)) and a constant
amplitude factor 2^(-l_packet/2). Bob regenerates the same packet locally,
applies the classical correction phase, reverses its computation and
applies his final Hadamards. The argument is linear in the original input,
so it also preserves external reference correlations within the intended
Fourier projection. No postselection is performed; all measurement outcomes
are included and corrected.

This establishes the fidelity in Section 1. No EPR pairs are supplied or
consumed in the implemented comparison. Quantum and returned classical
messages both have length l_packet. The implementation counts actual
expanded X/CX/CCX/CZ, H, controlled rotations, measurement and classical
correction instructions, rather than treating sorting or arithmetic as
opaque gates.

## 3. Compiled resource comparison

All depth/width/slot-layer counts use the abstract CCG-08 gate model.
Every elementary instruction (including a controlled rotation or measurement)
takes one local layer, dependencies on shared wires are respected, and
disjoint-wire instructions may run concurrently. Communication boundaries
are barriers. Width is reserved wire allocation, not minimal live coherent
memory. Direct evaluation is exact and uses the original rN-bit frequency
packet. Each compressed implementation has the same selected worst-case
fidelity floor as the corresponding CCG-08 full-ball point.

For r=8,N=16,w=13:

    resource                       direct       CCG-08 selected      CCG-09 fastest
    communicated qubits             128                 114                  120
    returned classical bits         128                 114                  120
    worst-case squared fidelity       1            .9979095459          .9979095459
    instructions                    672           2,438,614               22,002
    scheduled depth                  21           1,531,366                1,073
    peak Alice slots                256                 842                  328
    peak Bob slots                  272                 628                  344
    reserved slot-layers          7,120       1,294,832,932              413,036

The fastest new implementation uses the serial decision-control sorter and
the two-reversal unary preparation. Its instruction count is about 111 times
smaller and depth about 1,427 times smaller than CCG-08's selected-word compiler.
The full fanout sorter is slower at this point (depth 1,267 with parallel prep);
the simple ripple preparation has smaller instruction count (21,342) but
greater depth (1,370). All four variants are recorded. The direct baseline
still has much lower local costs.

For the ideal serial-link model of CCG-08, write tau_g for one local layer,
tau_Q for one transmitted logical qubit and tau_C for one returned classical
bit. Excluding equal startup terms, the packet variant beats direct in latency
when

    (rN-l_packet)(tau_Q+tau_C) > (D_packet-D_direct) tau_g.

The fastest r=8,N=16 packet threshold is 1052/8=131.5, versus
1531345/14=109381.7857... in CCG-08. The communication savings decrease from
14 to 8 qubits, but the break-even ratio improves by a factor of about 832.
At r=8,N=8 the packet needs 56 rather than 64 direct qubits, with depth 527,
so the threshold is 506/8=63.25. Three smaller or lower-rank test points
have no packet communication savings; their negative results remain in the
receipt. The compiler uses exact direct as a planning option in those cases.

This is an abstract link-vs-local-depth contract, not a hardware forecast.
No quantum routing, error-correction cycles, rotation synthesis, heterogeneous
gate times, link startup, parallel link bandwidth or physical memory errors
are measured. The large local cost of the packet still matters.

## 4. Exact block allocation with independent scheduling

For total N divisible by block length B, partition the inputs into N/B
disjoint blocks of equal length. Each block may independently use the direct
exact protocol or a packet with a publicly fixed w in [0,B). The choices are
made before seeing the inputs; a measurement of q or F to pick a block budget
would violate the coherence contract and is not used.

For a block with packet weight w, its Fourier projector is independent of
the input. For direct blocks the projector is identity. The combined ideal
output has uniform independent Fourier bits before phases. Thus the output of
the block protocols is the normalized projection onto the product of their
chosen balls, followed by the required phases and final Hadamards. Even for
an input entangled across blocks or with references the squared fidelity is

    F_total = product_i g_(w_i).

Exact direct contributes g=1. Each g has integer numerator over 2^B.
An exact dynamic program stores, for every feasible accumulated communication
cost c after each block, the largest attainable product numerator. The
transition multiplies by the candidate block numerator, adds its packet or
direct cost, and takes the maximum for equal c. Induction on the number of
blocks proves the DP frontier. Choose the smallest final c attaining the
rational target fidelity. Record an attaining block multiset and verify its
product and cost. Packet choices costing at least direct are dominated and
omitted.

This is exact communication minimization within the specified equal-block
family and available packet/direct choices. It does not minimize over general
oracle protocols or all unequal-length partitions. At equal cost the DP chooses
a maximum-fidelity plan; this need not be the least-depth plan among ties.

For each selected block type the compiler streams gate counts for four
routing/preparation variants and selects the minimum depth (then instruction
count for ties). Two schedules are charged:

* Parallel blocks: local gates act on disjoint registers, with common four
  stage barriers and serial concatenated messages. Each stage depth is the
  maximum of its blocks, its reserved width the sum. This assumes the needed
  local parallel hardware is available.
* Sequential blocks: run each block through all stages before starting the
  next, charge the sum of depths, and include all other blocks' retained input
  and output slots in the peak allocation. The communication bit counts
  are the same. Additional per-block link startup or feedback latency would
  have to be priced separately; it is excluded here.

Selected plans at r=8, N=128, target 99% squared fidelity:

    block B    quantum/classical   fidelity     total instructions   parallel depth   sequential depth
      direct       1024/1024       1.000000           5,376                 21                21
       16           992/992        .991664          90,696              1,073             4,376
       32           880/880        .990925         266,666              2,308             9,214
       64           800/800        .991870         383,730              5,429            10,858
      128           744/744        .991665         538,994             14,319            14,319

The direct row is a fully parallel unpartitioned baseline (not the serial
schedule of a particular small-block plan). At B=32, the DP selects two
blocks with w=23 and two with w=24. It saves 144 qubits; the parallel
break-even ratio is 2287/144=15.8819..., whereas the single-block packet
saves 280 qubits at ratio 14298/280=51.0643.... Sequential execution of the
B=32 plan reduces the reserved peak from Alice/Bob 2864/2992 slots to
1488/1616 slots, including retained data. It raises depth to 9,214.

At r=16,N=128,B=32, the DP selects 1632 transmitted qubits rather than
2048, fidelity .990925, and depth 2372; its parallel threshold is
2335/416=5.6130.... At r=8,N=256,B=32 it selects 1792 instead of 2048
qubits, fidelity .991621, depth 2308 and threshold 2287/256=8.9336....
These are particularly useful points for studying link economics under
a parallel local execution contract. They are not claims of advantage on
real networked quantum processors. Local instruction count and peak slot
allocation are separately charged in the receipt.

## 5. Reproduction and verification

From this directory, Node.js 18+ with no external dependencies:

    node compiler09.js > regenerated09.json
    cmp compiler09_receipt.json regenerated09.json
    node compiler09.js --emit 2 2 1 > example09.json
    node compiler08.js > regenerated08.json
    cmp compiler08_receipt.json regenerated08.json

The sample file compiler09_example.json contains the emitted fanout-sort,
parallel-preparation packet IR for r=2,N=2,w=1. The CLI prints indented JSON;
the archived example is compact, so compare parsed JSON for that command.
For the serial sorter use the optional argument 'serial' after the three
parameters.

The compiler imports CCG-08's gate counting and sparse statevector harness.
The only changes to compiler08.js are a module export and CLI guard and
an optional explicit stage/expected-fidelity override in its simulator.
The original default CCG-08 receipt was replayed byte-for-byte.

The CCG-09 regression covers 40 encoding configurations, 4,428 packet
checks, 18,200 remote-phase checks and 13,284 phase-correction checks.
Small fixtures enumerate all q and all allowed F; p is exhaustive at
rN<=4 and otherwise uses three controls, including a seeded input. The
larger fixtures are seeded and may repeat. Checks include the independent
classical sorting permutation, zero padding, restoring the original data,
zero history/fanout/padding workspace, reverse encoder cleanup, correct
phase against the uncompressed inner product, and regenerated packet
phase correction. These are exact computational-basis tests.

The sparse simulator runs 48 small full-protocol cases across six parameter
points, two sorters, two preparation variants, and two input fixtures
(all-active product and signed reference-correlated input). It includes all
packet-measurement outcomes. All match the analytic input-independent
fidelity within 1e-10 (maximum observed discrepancy 1.78e-15), report zero
residual workspace probability, and preserve norm and uniform erasure
outcomes to tolerance. These are floating-point checks, not interval
certificates or a hardware experiment. The mathematical argument above
covers arbitrary joint inputs independently of the finite regressions.

The receipt includes six matched resource comparisons and 19 exact
equal-block DP allocations across r=8/16 and N=128/256 at target 99%.
Every chosen plan is checked against the rational target and all lower
cost states in its DP frontier; its exact numerator is retained. Displayed
decimal fidelities are approximations to these exact dyadic probabilities.
The large gate counts are streamed from the circuit generator, not obtained
from simulated physical runtimes or big-O extrapolation. A same-runtime
remote replay should reproduce both receipts and the sample IR byte-for-byte;
different runtimes may round the floating-point diagnostics differently.

## 6. Boundaries and next steps

The raw mask packet gives up the exact enumerative communication optimum
in exchange for far lower local depth and simpler resource accounting.
It also deliberately replaces the q-dependent preparation with an
input-independent projection, retaining the worst-case guarantee but
sacrificing some favorable-input fidelity. The selected block length
depends on the assumed link/gate ratio, local memory availability and
startup latency.

Next optimize the routing and history register with bounded-width
networks, compress the mask separately where useful, and synthesize the
controlled rotations using a specified discrete gate library and rigorous
precision allocation. A network-aware experiment would need a physical
or logical link model that prices startup, entanglement generation,
classical feedback, error correction, and qubit lifetime. No new
general nonlattice minimax theorem, unrestricted expected-cost clean
frontier, BM-02 circuit lower bound, ECDLP hardness result or Shor
resource reduction follows here. No hardware job was run.
