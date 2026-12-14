import RhoFloor.Frontier.Track12Track19

/- Independent consumer tests. Use only Track 12 types in the contracts. -/
open RhoFloor.Frontier
open Track12 Track12Track19
open Filter Asymptotics
open scoped ENNReal

variable {n : ℕ} (C : MCCircuit (n * n + n * n) (n * n))

example (h : IsDegLeProgram 3 C.program) (hc : C.computes (f2MM n)) :
    f2MMTensorRank (n - Nat.sqrt (2 * cubicSpanDim C.program)) ≤ 2 * C.mcSize :=
  deg3_sharp_tensor_rank_le C h hc

example (h : IsAffineSteppedAbove3 C.program) (hc : C.computes (f2MM n)) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2)) ≤ 2 * C.mcSize :=
  affine_stepped_sharp_tensor_rank_le C h hc

-- The original affine-stepped statement still specializes with the same arguments.
example (h : IsAffineSteppedAbove3 C.program) (hc : C.computes (f2MM n)) :
    f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2)) ≤ 2 * C.mcSize :=
  track12_affine_stepped_unbounded_tensor_rank_le C h hc

example {r : ℕ} (hr : 1 ≤ r) (hc : C.computes (f2MM n)) (h : IsRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 +
      (r - 1) * degQuotDim C.program 3)) ≤ 2 * C.mcSize :=
  bounded_rank_deg4_sharp_tensor_rank_le hr C hc h

example (hc : C.computes (f2MM n)) (h : IsRankBoundedAbove3 1 C.program) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  simpa using bounded_rank_deg4_sharp_tensor_rank_le (le_refl 1) C hc h

example (h : ℕ) : f2MMTensorRank (0 - Nat.sqrt h) = 0 := by simp [tensorRank_zero]

example {h : ℕ} (hh : n * n ≤ h) : f2MMTensorRank (n - Nat.sqrt h) = 0 := by
  rw [(extracted_dim_eq_zero_iff n h).mpr (by simpa [sq] using hh), tensorRank_zero]

example {h : ℕ} (hh : h < n * n) : 0 < n - Nat.sqrt h :=
  Nat.sub_pos_of_lt (Nat.sqrt_lt.mpr hh)

example (h : IsDegLeProgram 3 C.program) (hc : C.computes (f2MM n))
    (lower : ∀ k : ℕ, (k : ℝ) ^ (9 / 4 : ℝ) ≤ (f2MMTensorRank k : ℝ)) :
    1 / 2 * (max 0 ((n : ℝ) - (2 * (C.mcSize : ℝ)) ^ (4 / 9 : ℝ))) ^ 2 ≤
      (cubicSpanDim C.program : ℝ) := by
  rw [one_div, inv_mul_eq_div]
  exact deg3_span_lower_real C h hc ((pow_iff_rpow _ _).mpr (lower _))

example (F : ∀ k : ℕ, MCCircuit (k * k + k * k) (k * k))
    (h : ∀ k, IsDegLeProgram 3 (F k).program) (hc : ∀ k, (F k).computes (f2MM k))
    (lower : ∀ k : ℕ, (k : ℝ) ^ (9 / 4 : ℝ) ≤ (f2MMTensorRank k : ℝ))
    (hm : (fun k => ((F k).mcSize : ℝ)) =o[atTop] (fun k => (k : ℝ) ^ (9 / 4 : ℝ))) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun k =>
      ENNReal.ofReal ((cubicSpanDim (F k).program : ℝ) / (k : ℝ) ^ 2)) atTop :=
  deg3_span_liminf F h hc (fun k => (pow_iff_rpow _ _).mpr (lower k)) hm
