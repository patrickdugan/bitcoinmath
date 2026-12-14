# Compose Track 12 degree erasure with Track 19 sharp square extraction

Addresses [open problem 3](https://github.com/futurepaul/bitcoinmath/blob/e66a17a019afe5dfe59047da033f276005e73301/OPEN_PROBLEMS.md).

[Track 23](https://github.com/futurepaul/bitcoinmath/blob/0aa9fdb8dbd2f05bd6614337d25165107e300fe6/PORTFOLIO.md)
lists this composition among its active goals. This change supplies the
polarized baseline for that effort. It leaves coupled embeddings to Track 23.

For every Track 12 degree-at-most-three circuit computing binary matrix
multiplication, this proves
`f2MMTensorRank (n - Nat.sqrt (2 * cubicSpanDim C.program)) ≤ 2 * C.mcSize`.
The new module preserves every wire, output, AND count and coefficient-rank
witness. Factoring the affine-stepped erasure proof leaves all old signatures
intact. The same extraction applies to affine-stepped programs and to the
existing rank-bounded peeling theorem with its full codimension budget.

The reduction has no external rank premise. Separate corollaries assume
`k ^ 9 ≤ f2MMTensorRank k ^ 4` and prove the finite span bound and, for
families with `m = o(n^(9/4))`, a lower limit of at least one half.
The result does not cover unrestricted circuits or exceed the half threshold
in open problem 9.

## Review and reproduce

Run `bash rhofloor/scripts/verify_bm02.sh` from the root with Lean 4.36.0.
The scoped build, independent statement tests, module-by-module kernel replay,
source scan and axiom audit cover the two source tracks and their bridge.
See `rhofloor/BM02_REPORT.md` for the exact claims, verification receipts and
external source comparison, and `rhofloor/bm02/NOTE.md` for the derivation.
