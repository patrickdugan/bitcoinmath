# BM-02: Track 12 / Track 19 composition candidate

Base: futurepaul/bitcoinmath at `e66a17a019afe5dfe59047da033f276005e73301`.
Target: OPEN_PROBLEMS.md #3. Status: **CANDIDATE; Lean build and axiom audit outstanding**.

## Mathematical composition

Track 12 step A erases cubic parts on a linear subspace of codimension
at most `2*t`, where `t = cubicSpanDim C.program`. Track 19 preserves
matrix multiplication of dimension `n - Nat.sqrt h` on such a subspace.
The candidate finite inequality is
`R_F2(MM_(n - floor(sqrt(2*t)))) <= 2*m`, with `m = C.mcSize`.
For the affine-stepped case replace `t` by `degQuotDim C.program 2`.

Under an additional tensor-rank lower bound `R_F2(MM_k) >= k^a` for
fixed `a > 2` and a family with `m = o(n^a)`, this inequality implies
`liminf t/n^2 >= 1/2`. Indeed the extracted dimension is at most
`(2*m)^(1/a) = o(n)`; hence `floor(sqrt(2*t)) >= n-o(n)`.
This conditional asymptotic implication is not separately formalized.
There is no claim about unrestricted circuits or a positive cubic-wire
lower bound in the absence of a circuit-size assumption.

## Changes

- Factor the existing affine-stepped erasure proof into a reusable witness
  in Track12. Preserve the original theorem and its statement.
- Track12Track19 imports both tracks and defines a structural translation
  of the circuits. It transports every wire, all outputs, gate count,
  finite-difference degree, and both coefficient-based square rank definitions.
- Compose the sharp restricted-degree bridge with both erasure certificates.
  The headline statements are in Track 12's original model.
- Provide an isolated build and an explicit 13-theorem axiom audit.

## Reproduce

From the checkout root:

```sh
bash rhofloor/scripts/verify_bm02.sh
```

The package pins Lean and Mathlib v4.36.0. The script builds the bridge
and imports with warnings treated as failures, and checks the axiom whitelist.

## Acceptance gates

1. Build with the pinned toolchain, zero errors/warnings.
2. Confirm all 13 public theorem dependencies pass the whitelist.
3. Confirm the original affine-stepped theorem signature is unchanged.
4. Review the degree definitions, circuit translation and rank equivalence
   in the Lean statements, including n=0 and large codimension.
5. Only after these gates, consider an upstream PR.

## Evidence and limitations

Source declarations and proof interfaces were inspected at the pinned base.
The shell has neither Lean nor Lake and cannot resolve github.com.
The connector can write contents but cannot run Lean. The recursive circuit
translation, finite-direction tail conversion, and coefficient decomposition
coercions still need kernel checking. No compiled declaration count,
successful CI, or completed proof is claimed.
