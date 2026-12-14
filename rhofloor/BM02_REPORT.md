# BM-02 · Sharp degree erasure for binary matrix multiplication

**BM02_VERIFIED · BM02_EXTENDED · BM02_DEG4_EXTENDED**

[Open problem 3](../OPEN_PROBLEMS.md) asked for one Lean composition in
Track 12's original circuit model. The [bridge](RhoFloor/Frontier/Track12Track19.lean)
proves it for degree at most three, affine-stepped programs and structured
rank-bounded peeling. Only the quantitative span corollaries require a
tensor-rank lower bound.

- Upstream comparison base `e66a17a019afe5dfe59047da033f276005e73301`
- Candidate baseline `eafb6dca16e1f9b5f177ce5daa891be2e926bc42`
- [Verified proof and verifier revision](https://github.com/patrickdugan/bitcoinmath/commit/2fbb687da3d71a0a2e9721d98735423c6c880429)
- [Technical note](bm02/NOTE.md) · [Proposed upstream description](bm02/UPSTREAM_PR.md)

Upstream [0aa9fdb](https://github.com/futurepaul/bitcoinmath/commit/0aa9fdb8dbd2f05bd6614337d25165107e300fe6)
adds a portfolio entry for Track 23, including this composition. Only
`PORTFOLIO.md` changed since the comparison base. The proof revision
merged cleanly in a local `git merge-tree` check. Coordinate with the
Track 23 authors before external submission.

## Verified statements

In namespace `RhoFloor.Frontier.Track12Track19`, the following statements use
natural subtraction and floor square root. The [full Lean transcript](bm02/receipts/clean.txt)
gives the types and axiom sets of all 25 public theorem additions, including
`Track12.track12_affine_stepped_erasure`. The statements below use the
module's open namespaces `Filter` and `Asymptotics` and scopes `ENNReal`
and `Topology`.

```lean
theorem deg3_sharp_tensor_rank_le {n : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : Track12.IsDegLeProgram 3 C.program)
    (hcomp : C.computes (Track12.f2MM n)) :
    Track12.f2MMTensorRank (n - Nat.sqrt (2 * Track12.cubicSpanDim C.program)) ≤
      2 * C.mcSize

theorem affine_stepped_sharp_tensor_rank_le {n : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (haff : Track12.IsAffineSteppedAbove3 C.program)
    (hcomp : C.computes (Track12.f2MM n)) :
    Track12.f2MMTensorRank (n - Nat.sqrt (2 * Track12.degQuotDim C.program 2)) ≤
      2 * C.mcSize

theorem bounded_rank_deg4_sharp_tensor_rank_le {n r : ℕ} (hr : 1 ≤ r)
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (Track12.f2MM n))
    (hrk : Track12.IsRankBoundedAbove3 r C.program) :
    Track12.f2MMTensorRank (n - Nat.sqrt (2 * Track12.degQuotDim C.program 2 +
      (r - 1) * Track12.degQuotDim C.program 3)) ≤ 2 * C.mcSize

theorem deg3_span_lower_nat {n q : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : Track12.IsDegLeProgram 3 C.program)
    (hcomp : C.computes (Track12.f2MM n))
    (hl : let k := n - Nat.sqrt (2 * Track12.cubicSpanDim C.program)
          k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hq : (2 * C.mcSize) ^ 4 < (q + 1) ^ 9) :
    (n - q) ^ 2 ≤ 2 * Track12.cubicSpanDim C.program

theorem deg3_span_lower_real {n : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : Track12.IsDegLeProgram 3 C.program)
    (hcomp : C.computes (Track12.f2MM n))
    (hl : let k := n - Nat.sqrt (2 * Track12.cubicSpanDim C.program)
          k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4) :
    (max 0 ((n : ℝ) - (2 * (C.mcSize : ℝ)) ^ (4 / 9 : ℝ))) ^ 2 / 2 ≤
      (Track12.cubicSpanDim C.program : ℝ)

theorem deg3_span_liminf
    (C : ∀ n : ℕ, Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : ∀ n, Track12.IsDegLeProgram 3 (C n).program)
    (hcomp : ∀ n, (C n).computes (Track12.f2MM n))
    (hl : ∀ k, k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hm : (fun n => ((C n).mcSize : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (9 / 4 : ℝ))) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun n =>
      ENNReal.ofReal ((Track12.cubicSpanDim (C n).program : ℝ) / (n : ℝ) ^ 2)) atTop

theorem affine_stepped_span_liminf
    (C : ∀ n : ℕ, Track12.MCCircuit (n * n + n * n) (n * n))
    (haff : ∀ n, Track12.IsAffineSteppedAbove3 (C n).program)
    (hcomp : ∀ n, (C n).computes (Track12.f2MM n))
    (hl : ∀ k, k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hm : (fun n => ((C n).mcSize : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (9 / 4 : ℝ))) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun n =>
      ENNReal.ofReal ((Track12.degQuotDim (C n).program 2 : ℝ) / (n : ℝ) ^ 2)) atTop
```

## Semantic review

1. **Circuit and truth table.** Both models concatenate the flattened left
   and right matrices, indexing row-major entries. Both fold XOR over AND
   products, with the same empty-output convention. Lean proves `f2MM_eq`
   by definitional equality. The translation copies constants, masks and
   both operands. Induction on the gate prefix proves equality of the full
   vector obtained by appending an AND to all prior wires. Restricting a
   wire to the same submodule commutes with translation by function
   extensionality. Outputs agree pointwise and the AND count is definitionally
   unchanged. No separate-input, depth or syntactic degree restriction is added.
2. **Degree.** Directions act by $f(x+v)+f(x)$ over the binary field.
   `Fin.tail` and successor indexing agree in the inductive step.
   Extensionality equates vanishing as a function with pointwise vanishing.
   The premise covers every wire. `cubicSpanDim` counts the dimension of
   their classes modulo degree at most two, including dependencies.
3. **Rank.** Track 12 takes the natural infimum of the square witness set.
   Schoolbook multiplication makes the set nonempty even at side zero.
   Track 19 uses a least rectangular witness at the square parameters.
   Copying U, V, W and their coefficient equation both ways proves equality
   of the minima. The reduction uses the square theorem directly, without
   tensor cubing, border rank or extension of the field.
4. **Hypotheses.** A gate wire above degree three in the affine-stepped
   model must admit a factorization using prior wires with an affine operand.
   The rank-bounded version requires an operand expressible as at most
   $r$ products of linear forms plus an affine function. The other operand
   can have higher degree. The peeling theorem needs $r\ge1$ and already
   gives the subspace for the displayed budget. At $r=1$ the penalty vanishes.
   Neither structured hypothesis imposes an overall degree-four ceiling.
5. **Truncation.** With $h$ the budget, $k=0$ iff $n^2\le h$, and rank at
   zero is zero. In particular the theorem holds for $n=0$ and arbitrarily
   large budgets. For $h<n^2$ it gives a positive side. The real bound uses
   $n\le k+\lfloor\sqrt{2t}\rfloor$, valid even after saturation.

## Conditional consequences

Write $m$ for the AND count, $t$ for the cubic span dimension, and
$R(k)$ for Track 12 binary tensor rank. At the extracted side $k$,
`pow_iff_rpow` equates $k^9\le R(k)^4$ with $k^{9/4}\le R(k)$.
The integer statement allows any $q$ with $(2m)^4<(q+1)^9$.
Choosing the least one gives the exact rounded bound. The real statement is
$t\ge\max(0,n-(2m)^{4/9})^2/2$.

For a family, the rank bound is explicit at all sizes. Little-o gives
$(2m/n^{9/4})^{4/9}\to0$. For positive $n$ the normalized finite lower
bound is half the square of the positive part of one minus this expression.
Its limit is $1/2$. The liminf uses extended nonnegative reals to include
divergence to infinity without an extra boundedness hypothesis. The value at
zero has no effect on the limit at infinity. `affine_stepped_span_liminf`
has the same conclusion for the full quotient dimension modulo degree two.

### External source audit

The [formalization guide](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) identifies the November 24
paper *The matrix multiplication exponent is nine fourths*. The following
is a source-level check against `openai/math` at `0a7d702ba75db81ba09de7600adeefcd637588c1`.

- [FieldFormula.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/FieldFormula.lean#L8-L16)
  states `omega_eq` for every field. Applying
  [square_iff_prime_ranks](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent.lean#L44-L52)
  in the forward direction at prime 2 gives $k^9\le R^4$ for every
  coefficient decomposition of length $R$ when $k\ge2$.
- Independently, [omega_lt_of_rank](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/RankCriterion.lean#L57-L66)
  turns a single strict counterexample into a strictly smaller exponent.
  This is why the pointwise conclusion has no asymptotic constant loss.
- [RankLE](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/RationalCircuits.lean#L46-L51)
  uses pairs $x=(a,b), y=(c,d), z=(i,j)$ for the two inputs and output.
  Its indicator tests $a=i$, $b=c$, $d=j$. Reversing the first equality
  gives precisely the Track 12 condition. `rank_lower_of_coeff_bound`
  checks that interface in Lean, handling $k=0$ by arithmetic and $k=1$
  by excluding an empty sum for the unique nonzero coefficient.

The external project [pins Lean 4.34.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain).
It was neither imported nor rebuilt here. The local kernel audit covers
the implication from the stated rank hypothesis. It makes no independent
certification claim for the external exponent proof.

## Limitations

[Track 12](RhoFloor/Frontier/Track12.lean) proves that its explicit
`deg4WallDeg2Fn` resists all affine restrictions of codimension at most
$r$ for $r\ge1$, while $r+1$ cuts suffice. This rules out a uniform
rank-independent cost for erasing an arbitrary such quartic by restriction.
It does not exclude a method exploiting the global computation of matrix
multiplication. [Track 19](RhoFloor/Frontier/Track19.lean) proves the
polarized obstruction at codimension $D^2$ for every $D\le n$. A larger
guaranteed square from the same method would need more than codimension.
Unrestricted circuits and the strict improvement in open problem 9 remain open.

## Reproduction and evidence

From the repository root, use the pinned toolchain in `rhofloor` and run

```bash
bash rhofloor/scripts/verify_bm02.sh
python3 rhofloor/bm02/receipts/compare.py
```

The second command needs the upstream base in Git history. It reconstructs
the original Track 12 file by inlining the factored witness, retaining the
old theorem header. The result and unchanged Track 19 match upstream byte
for byte. [Independent checks](bm02/receipts/comparison.txt) also cover
2,244,422 integer triples. [Consumer tests](scripts/BM02Checks.lean)
typecheck the expected results using the original types, including the old
affine statement, the rank-one specialization and boundary cases.

- [Baseline](bm02/receipts/baseline.txt) failed with one wire-restriction
  type mismatch and three linter warnings. The fix supplies equality under
  the binder explicitly and removes redundant tactics.
- [Independent runs and fingerprints](bm02/receipts/independent.txt) show both
  standalone tracks compiled without diagnostics. An optional combined
  replay exited 139. All three separate kernel replays succeeded. The
  verifier uses one process per module.
- [Clean run](bm02/receipts/clean.txt) used a fresh clone without a Lake
  build tree, fresh Git dependency checkouts at the manifest revisions,
  and the downloaded Mathlib cache archives. Lean 4.36.0 at `611c117`,
  Mathlib `fc4f59e`, four Lean threads. The scoped build and audits ran in
  234.37s with peak RSS 5,352,908 KiB. Wall time includes cache restoration. Peak RSS measures
  the largest child process via Linux `getrusage(RUSAGE_CHILDREN)`.
- Zero errors or warnings on the clean run. The repository's kernel
  dependency audit and token scan covered 1,612 declarations across the
  three modules (1,111 + 462 + 39), including private declarations.
  Zero violations. Of the 25 public additions, `circuit_size_to19` uses
  only `propext`. Each other theorem uses exactly `propext`,
  `Classical.choice` and `Quot.sound`. The scan targets three modules.
  The axiom check follows their transitive dependencies.
