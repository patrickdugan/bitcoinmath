module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import RhoFloor.Frontier.Track12
public import RhoFloor.Frontier.Track19

/-! # Track 12 + Track 19: sharp degree-erasure composition -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track12Track19

open scoped BigOperators Matrix

def to19Affine {k : ℕ} (a : Track12.MCAffine k) : Track19.MCAffine k :=
  ⟨a.const, a.mask⟩

def to19Gate {n g : ℕ} (line : Track12.MCGate n g) : Track19.MCGate n g :=
  ⟨to19Affine line.lhs, to19Affine line.rhs⟩

def to19Program {n : ℕ} :
    ∀ {g : ℕ}, Track12.MCProgram n g → Track19.MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line => .gate (to19Program prev) (to19Gate line)

def to19Circuit {n m : ℕ} (C : Track12.MCCircuit n m) : Track19.MCCircuit n m :=
  ⟨C.mcSize, to19Program C.program, fun j => to19Affine (C.outputs j)⟩

theorem affine_eval_to19 {k : ℕ} (a : Track12.MCAffine k) (x : Fin k → Bool) :
    (to19Affine a).eval x = a.eval x := by
  rfl

theorem allWires_to19 {n g : ℕ} (P : Track12.MCProgram n g) (x : Fin n → Bool) :
    (to19Program P).allWires x = P.allWires x := by
  induction P with
  | empty => rfl
  | gate prev line ih =>
    simp only [to19Program, Track19.MCProgram.allWires, Track12.MCProgram.allWires,
      ih, to19Gate, affine_eval_to19]

theorem wireZ2_to19 {n g : ℕ} (P : Track12.MCProgram n g)
    (i : Fin (n + g)) (x : Fin n → ZMod 2) :
    (to19Program P).wireZ2 i x = P.wireZ2 i x := by
  unfold Track19.MCProgram.wireZ2 Track12.MCProgram.wireZ2
  rw [allWires_to19]
  rfl

theorem circuit_eval_to19 {n m : ℕ} (C : Track12.MCCircuit n m) (x : Fin n → Bool) :
    (to19Circuit C).eval x = C.eval x := by
  funext j
  change (to19Affine (C.outputs j)).eval ((to19Program C.program).allWires x) =
    (C.outputs j).eval (C.program.allWires x)
  rw [allWires_to19, affine_eval_to19]

theorem circuit_size_to19 {n m : ℕ} (C : Track12.MCCircuit n m) :
    (to19Circuit C).mcSize = C.mcSize := rfl

theorem f2MM_eq (n : ℕ) : Track19.f2MM n = Track12.f2MM n := by
  rfl

/-- Both tracks iterate the same finite difference, with different spelling of
the tail of the direction tuple. -/
theorem derivIter_eq {E : Type*} [AddCommGroup E] {k : ℕ} (f : E → ZMod 2) :
    ∀ v : Fin k → E, Track19.f2DerivIter v f = Track12.f2DerivIter v f := by
  induction k with
  | zero =>
    intro v
    rfl
  | succ k ih =>
    intro v
    exact congrArg (Track19.f2Deriv (v 0)) (ih (fun i => v i.succ))

/-- Track 12 uses function equality to zero; Track 19 uses pointwise equality. -/
theorem degree_iff {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) :
    Track12.IsDegLe d f ↔ Track19.IsDegLe d f := by
  constructor
  · intro h v x
    rw [derivIter_eq f v]
    exact congrFun (h v) x
  · intro h v
    funext x
    change Track12.f2DerivIter v f x = 0
    simpa only [derivIter_eq] using h v x

/-- Transport minimum coefficient-decomposition witnesses in both directions.
This includes the case of matrices of size zero. -/
theorem tensorRank_eq (n : ℕ) :
    Track12.f2MMTensorRank n = Track19.f2MMTensorRank n := by
  apply le_antisymm
  · let D := Track19.mmRectTensorRank_decomp (ZMod 2) n n n
    exact Track12.f2MMTensorRank_le_of_decomp
      ({ U := D.U, V := D.V, W := D.W, spec := D.spec } :
        Track12.F2MMBilinearDecomp n (Track19.f2MMTensorRank n))
  · have hne : { R : ℕ | Nonempty (Track12.F2MMBilinearDecomp n R) }.Nonempty :=
      ⟨n * n * n, ⟨Track12.f2MMBilinearDecomp_schoolbook n⟩⟩
    have hmem : Nonempty (Track12.F2MMBilinearDecomp n (Track12.f2MMTensorRank n)) :=
      Nat.sInf_mem hne
    obtain ⟨D⟩ := hmem
    exact Track19.mmRectTensorRank_le_of_decomp
      ({ U := D.U, V := D.V, W := D.W, spec := D.spec } :
        Track19.MMRectBilinearDecomp (ZMod 2) n n n (Track12.f2MMTensorRank n))

/-- Apply Track 19 to an original Track 12 circuit with the same wire
functions, subspace, and number of AND gates. -/
theorem sharp_subspace_tensor_rank_le {n h : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (Track12.f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize),
      Track12.IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    Track12.f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize := by
  let C' := to19Circuit C
  have hc : C'.computes (Track19.f2MM n) := by
    intro x
    change (to19Circuit C).eval x = Track19.f2MM n x
    rw [circuit_eval_to19, f2MM_eq]
    exact hcomp x
  have hd : ∀ i : Fin (n * n + n * n + C'.mcSize),
      Track19.IsDegLe 2 (fun x : V => C'.program.wireZ2 i x.1) := by
    intro i
    change Track19.IsDegLe 2 (fun x : V => (to19Program C.program).wireZ2 i x.1)
    have heq : (fun x : V => (to19Program C.program).wireZ2 i x.1) =
        (fun x : V => C.program.wireZ2 i x.1) :=
      funext fun x => wireZ2_to19 C.program i x.1
    rw [heq]
    exact (degree_iff 2 _).mp (hdeg2 i)
  rw [tensorRank_eq]
  exact Track19.track19_subspace_deg2_sharp_square_tensor_rank_le C' hc V hcodim hd

/-- Open problem #3: compose cubic erasure with sharp square extraction. -/
theorem deg3_sharp_tensor_rank_le {n : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : Track12.IsDegLeProgram 3 C.program)
    (hcomp : C.computes (Track12.f2MM n)) :
    Track12.f2MMTensorRank (n - Nat.sqrt (2 * Track12.cubicSpanDim C.program)) ≤
      2 * C.mcSize := by
  obtain ⟨V, hcodim, hdeg2⟩ := Track12.stepA_deg3_program_erasure C.program hdeg
  exact sharp_subspace_tensor_rank_le C hcomp V hcodim hdeg2

/-- The corresponding bound for unbounded-degree affine-stepped circuits.
The dimension counts all wire classes modulo degree at most two. -/
theorem affine_stepped_sharp_tensor_rank_le {n : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (haff : Track12.IsAffineSteppedAbove3 C.program)
    (hcomp : C.computes (Track12.f2MM n)) :
    Track12.f2MMTensorRank (n - Nat.sqrt (2 * Track12.degQuotDim C.program 2)) ≤
      2 * C.mcSize := by
  obtain ⟨V, hcodim, hdeg2⟩ := Track12.track12_affine_stepped_erasure C haff
  exact sharp_subspace_tensor_rank_le C hcomp V hcodim hdeg2

/-- Track 12's structured peeling budget, with sharp square extraction. The hypothesis
is on factorizations of wires above degree three, with no global depth bound. -/
theorem bounded_rank_deg4_sharp_tensor_rank_le {n r : ℕ} (hr : 1 ≤ r)
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (Track12.f2MM n))
    (hrk : Track12.IsRankBoundedAbove3 r C.program) :
    Track12.f2MMTensorRank (n - Nat.sqrt (2 * Track12.degQuotDim C.program 2 +
      (r - 1) * Track12.degQuotDim C.program 3)) ≤ 2 * C.mcSize := by
  obtain ⟨V, hcodim, hdeg2⟩ := Track12.track12_bounded_rank_deg4_peeling hr C.program hrk
  exact sharp_subspace_tensor_rank_le C hcomp V hcodim hdeg2

/-- Extraction returns dimension zero precisely from the square threshold onward. -/
theorem extracted_dim_eq_zero_iff (n h : ℕ) : n - Nat.sqrt h = 0 ↔ n ^ 2 ≤ h :=
  Nat.sub_eq_zero_iff_le.trans Nat.le_sqrt'

theorem tensorRank_zero : Track12.f2MMTensorRank 0 = 0 :=
  Nat.eq_zero_of_le_zero
    (Track12.f2MMTensorRank_le_of_decomp (Track12.f2MMBilinearDecomp_schoolbook 0))

/-! ### Conditional consequences

The only rank input for a single circuit is the lower bound at its extracted dimension.
Write the hypothesis with integer powers to avoid rounding a real threshold. -/

theorem extracted_pow_le {k m : ℕ} (hu : Track12.f2MMTensorRank k ≤ 2 * m)
    (hl : k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4) :
    k ^ 9 ≤ (2 * m) ^ 4 :=
  hl.trans (Nat.pow_le_pow_left hu 4)

/-- Take the smallest admissible q for the exact integer threshold. -/
theorem deg3_span_lower_nat {n q : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : Track12.IsDegLeProgram 3 C.program)
    (hcomp : C.computes (Track12.f2MM n))
    (hl : let k := n - Nat.sqrt (2 * Track12.cubicSpanDim C.program)
          k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hq : (2 * C.mcSize) ^ 4 < (q + 1) ^ 9) :
    (n - q) ^ 2 ≤ 2 * Track12.cubicSpanDim C.program := by
  have hk := (extracted_pow_le (deg3_sharp_tensor_rank_le C hdeg hcomp) hl).trans_lt hq
  have hlt := lt_of_not_ge (fun h => hk.not_ge (Nat.pow_le_pow_left h 9))
  exact Nat.le_sqrt'.mp (by omega)

/-- Equivalence with the real exponent in the external lower bound. -/
theorem pow_iff_rpow (k R : ℕ) : k ^ 9 ≤ R ^ 4 ↔ (k : ℝ) ^ (9 / 4 : ℝ) ≤ R := by
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 4 by norm_num),
    ← Real.rpow_mul (by positivity)]
  norm_num
  exact_mod_cast Iff.rfl

/-- Adapter for the external square coefficient bound (pairs ordered left, right,
output). Only dimensions at least two require the external estimate. -/
theorem rank_lower_of_coeff_bound
    (h : ∀ k R : ℕ, 2 ≤ k →
      (∃ a b c : Fin R → Fin k × Fin k → ZMod 2, ∀ x y z : Fin k × Fin k,
        ∑ i : Fin R, a i x * b i y * c i z =
          if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0) →
      (k : ℝ) ^ (9 / 4 : ℝ) ≤ R)
    (k : ℕ) : k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4 := by
  let D := Track19.mmRectTensorRank_decomp (ZMod 2) k k k
  rw [tensorRank_eq]
  by_cases hk : 2 ≤ k
  · apply (pow_iff_rpow _ _).mpr
    apply h _ _ hk
    refine ⟨fun i x => D.U i x.1 x.2, fun i y => D.V i y.1 y.2,
      fun i z => D.W i z.1 z.2, fun x y z => ?_⟩
    simpa only [eq_comm (a := x.1)] using D.spec z.1 z.2 x.1 x.2 y.1 y.2
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp
  · have hpos : 0 < Track19.f2MMTensorRank 1 := by
      by_contra! hzero
      have hD : Nonempty (Track19.MMRectBilinearDecomp (ZMod 2) 1 1 1 0) := by
        rw [← Nat.eq_zero_of_le_zero hzero]
        exact ⟨D⟩
      obtain ⟨D₀⟩ := hD
      simpa using D₀.spec 0 0 0 0 0 0
    simpa using Nat.pow_le_pow_left hpos 4

/-- Invert the integer power inequality, keeping the truncation when the budget
is larger than the dimension squared. -/
theorem span_lower_real {n t m : ℕ} (hu : Track12.f2MMTensorRank (n - Nat.sqrt (2 * t)) ≤ 2 * m)
    (hl : let k := n - Nat.sqrt (2 * t)
          k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4) :
    (max 0 ((n : ℝ) - (2 * (m : ℝ)) ^ (4 / 9 : ℝ))) ^ 2 / 2 ≤ t := by
  let k := n - Nat.sqrt (2 * t)
  have hk : (k : ℝ) ^ (9 / 4 : ℝ) ≤ 2 * (m : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (pow_iff_rpow k (2 * m)).mp (extracted_pow_le hu hl)
  have hk' := Real.rpow_le_rpow (by positivity) hk (show (0 : ℝ) ≤ 4 / 9 by norm_num)
  rw [← Real.rpow_mul (by positivity), show (9 / 4 : ℝ) * (4 / 9) = 1 by norm_num,
    Real.rpow_one] at hk'
  have hn : (n : ℝ) ≤ k + (Nat.sqrt (2 * t) : ℝ) := by
    exact_mod_cast (show n ≤ k + Nat.sqrt (2 * t) by unfold k; omega)
  have hd : max 0 ((n : ℝ) - (2 * (m : ℝ)) ^ (4 / 9 : ℝ)) ≤ (Nat.sqrt (2 * t) : ℝ) :=
    max_le (by positivity) (by linarith)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (pow_le_pow_left₀ (by positivity) hd 2).trans ?_
  rw [mul_comm (t : ℝ)]
  exact_mod_cast Nat.sqrt_le' (2 * t)

theorem deg3_span_lower_real {n : ℕ}
    (C : Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : Track12.IsDegLeProgram 3 C.program)
    (hcomp : C.computes (Track12.f2MM n))
    (hl : let k := n - Nat.sqrt (2 * Track12.cubicSpanDim C.program)
          k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4) :
    (max 0 ((n : ℝ) - (2 * (C.mcSize : ℝ)) ^ (4 / 9 : ℝ))) ^ 2 / 2 ≤
      (Track12.cubicSpanDim C.program : ℝ) :=
  span_lower_real (deg3_sharp_tensor_rank_le C hdeg hcomp) hl

open Filter Asymptotics
open scoped ENNReal Topology

/-- The finite lower bound divided by n² tends to 1/2 under the little-o hypothesis. -/
private theorem tendsto_normalized_lower {m : ℕ → ℕ}
    (hm : (fun n => (m n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (9 / 4 : ℝ))) :
    Tendsto (fun n : ℕ => (max 0 ((n : ℝ) - (2 * (m n : ℝ)) ^ (4 / 9 : ℝ))) ^ 2 / 2 /
      (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h : Tendsto (fun n => 2 * (m n : ℝ) / (n : ℝ) ^ (9 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hm.tendsto_div_nhds_zero.const_mul 2
  have hroot := h.rpow_const_nhds_zero (show (0 : ℝ) < 4 / 9 by norm_num)
  have hlim := ((tendsto_const_nhds (x := (0 : ℝ))).max
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hroot)).pow 2
  have hhalf := hlim.div_const 2
  rw [sub_zero, max_eq_right zero_le_one, one_pow] at hhalf
  refine hhalf.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hn'.le,
    show (9 / 4 : ℝ) * (4 / 9) = 1 by norm_num, Real.rpow_one, div_right_comm _ 2,
    ← div_pow, ← max_div_div_right hn'.le, zero_div, sub_div, div_self hn'.ne']

/-- Use the extended nonnegative reals so an unbounded ratio tending to infinity
is included. The upper bound may come from either erasure theorem. -/
theorem span_liminf {t m : ℕ → ℕ}
    (hu : ∀ n, Track12.f2MMTensorRank (n - Nat.sqrt (2 * t n)) ≤ 2 * m n)
    (hl : ∀ k, k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hm : (fun n => (m n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (9 / 4 : ℝ))) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun n => ENNReal.ofReal ((t n : ℝ) / (n : ℝ) ^ 2)) atTop := by
  have h := (ENNReal.tendsto_ofReal (tendsto_normalized_lower hm)).liminf_eq
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  rw [← h]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (span_lower_real (hu n) (hl _)) (sq_nonneg (n : ℝ))))

/-- Conditional cubic-span density for a family in the original Track 12 model. -/
theorem deg3_span_liminf
    (C : ∀ n : ℕ, Track12.MCCircuit (n * n + n * n) (n * n))
    (hdeg : ∀ n, Track12.IsDegLeProgram 3 (C n).program)
    (hcomp : ∀ n, (C n).computes (Track12.f2MM n))
    (hl : ∀ k, k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hm : (fun n => ((C n).mcSize : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (9 / 4 : ℝ))) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun n =>
      ENNReal.ofReal ((Track12.cubicSpanDim (C n).program : ℝ) / (n : ℝ) ^ 2)) atTop :=
  span_liminf (fun n => deg3_sharp_tensor_rank_le (C n) (hdeg n) (hcomp n)) hl hm

theorem affine_stepped_span_liminf
    (C : ∀ n : ℕ, Track12.MCCircuit (n * n + n * n) (n * n))
    (haff : ∀ n, Track12.IsAffineSteppedAbove3 (C n).program)
    (hcomp : ∀ n, (C n).computes (Track12.f2MM n))
    (hl : ∀ k, k ^ 9 ≤ Track12.f2MMTensorRank k ^ 4)
    (hm : (fun n => ((C n).mcSize : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (9 / 4 : ℝ))) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun n =>
      ENNReal.ofReal ((Track12.degQuotDim (C n).program 2 : ℝ) / (n : ℝ) ^ 2)) atTop :=
  span_liminf (fun n => affine_stepped_sharp_tensor_rank_le (C n) (haff n) (hcomp n)) hl hm

end RhoFloor.Frontier.Track12Track19
