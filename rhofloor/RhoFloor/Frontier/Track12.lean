module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

/-!
# Track 12 (`Track 8B`): Polarized Orthogonal-Pair Compression (`1/8 → 1/4`)
  & Structured Degree-4 Peeling on `MM_n`

Self-contained Lean 4 formalization importing only Mathlib4
(zero `sorry`, zero custom `axiom`, zero `native_decide`;
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Contents
1. **Section 1 — Shared Foundation, Rectangular Tensor Rank, & Perturbed Polarized Deg-2 Bridge**
2. **Section 2 — [FRONTIER A ADVANCE] Polarized Constraint Splitting & Orthogonal-Pair Step B (`k = n - ⌈√(2h)⌉`, `1/8 → 1/4`)**
3. **Section 3 — [FRONTIER A WALLS] Exact Sharp Non-Vanishing Walls: Product-Form (`h = n²/2`) vs Polarized (`h = n²`)**
4. **Section 4 — [FRONTIER B ADVANCE] Rank-Parameterized Degree-4 Peeling (`2 t_{≥3} + (r-1) t_{≥4}`) & Matrix-Aware Block Composition**
5. **Section 5 — [FRONTIER B WALLS] Exact Sharp Degree-4 Walls (`c_{4→2}(r) = r + 1` & Delocalized Separated `(A, B)` Quartics)**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track12

open scoped BigOperators Matrix

/-! ## Section 1: Shared Foundation (aligned with `Track8.lean`) & Rectangular Tensor Rank -/

/-! ### 1.1 Basic `ZMod 2`, `Bool`, and `ceilSqrt` Bridges -/

/-- Map a Boolean bit to `𝔽₂`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map an element of `𝔽₂` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd rfl hx
  · rfl

lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z <;> rfl

lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> rfl

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma z2ToBool_eq_iff (a b : ZMod 2) : z2ToBool a = z2ToBool b ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma zmod2_vec_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := by rw [← add_smul]
    _ = 0 := by rw [zmod2_one_add_one, zero_smul]

/-- Ceiling integer square root `⌈√h⌉`, exact for all `h : ℕ`. -/
def ceilSqrt (h : ℕ) : ℕ :=
  if h = 0 then 0 else Nat.sqrt (h - 1) + 1

lemma ceilSqrt_zero : ceilSqrt 0 = 0 := rfl

lemma le_ceilSqrt_sq (h : ℕ) : h ≤ ceilSqrt h * ceilSqrt h := by
  unfold ceilSqrt
  split_ifs with h0
  · subst h0; simp
  · have h1 : h - 1 < (Nat.sqrt (h - 1) + 1) * (Nat.sqrt (h - 1) + 1) :=
      Nat.lt_succ_sqrt (h - 1)
    omega

lemma ceilSqrt_le_iff {h ℓ : ℕ} : ceilSqrt h ≤ ℓ ↔ h ≤ ℓ * ℓ := by
  constructor
  · intro hle
    exact le_trans (le_ceilSqrt_sq h) (Nat.mul_le_mul hle hle)
  · intro hsq
    unfold ceilSqrt
    split_ifs with h0
    · exact Nat.zero_le _
    · have hlt : h - 1 < ℓ * ℓ := by omega
      have hsqlt : Nat.sqrt (h - 1) < ℓ := by
        by_contra hge
        push Not at hge
        have h1 : ℓ * ℓ ≤ Nat.sqrt (h - 1) * Nat.sqrt (h - 1) := Nat.mul_le_mul hge hge
        have h2 : Nat.sqrt (h - 1) * Nat.sqrt (h - 1) ≤ h - 1 := Nat.sqrt_le (h - 1)
        omega
      omega

lemma ceilSqrt_mono {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) : ceilSqrt h₁ ≤ ceilSqrt h₂ :=
  ceilSqrt_le_iff.mpr (le_trans h (le_ceilSqrt_sq h₂))

/-! ### 1.2 Multiplicative Complexity Circuit Model (aligned with `Track3Bridge` / `MulMCAllN`) -/

/-- Affine Boolean forms have free wiring in the multiplicative complexity model. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

/-- The `i`-th wire of `P` viewed as a function `(Fin n → 𝔽₂) → 𝔽₂`. -/
def MCProgram.wireZ2 {n g : ℕ} (P : MCProgram n g) (i : Fin (n + g))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Binary matrix multiplication `F2MM_{p,k,q}` (row-major inputs and outputs). -/
def f2MMRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool := fun idx =>
  if hq : 0 < q then
    let i := idx.1 / q
    let j := idx.1 % q
    have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
    have hj : j < q := Nat.mod_lt _ hq
    (List.finRange k).foldl
      (fun acc r =>
        xor acc (x (Fin.castAdd (k * q) ⟨i * k + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i * k))
            (Nat.succ_mul i k ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))⟩) &&
        x (Fin.natAdd (p * k) ⟨r.1 * q + j,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r.1 * q))
            (Nat.succ_mul r.1 q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt r.isLt))⟩)))
      false
  else false

/-- Square `n × n` binary matrix multiplication `F2MM_n`. -/
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma list_finRange_map_sum {k : ℕ} (h : Fin k → ZMod 2) :
    ((List.finRange k).map h).sum = ∑ r : Fin k, h r := by
  rw [← Fin.sum_univ_def]

/-- Row-major equivalence `Fin n × Fin n ≃ Fin (n * n)` sending `(i, j) ↦ i * n + j`. -/
def matIdxEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) :=
  finProdFinEquiv

/-- Row-major index `(i, j) ↦ i * n + j` in `Fin (n * n)`. -/
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matIdxEquiv n (i, j)

lemma matIdx_val {n : ℕ} (i j : Fin n) : (matIdx i j).1 = i.1 * n + j.1 := by
  simp [matIdx, matIdxEquiv, finProdFinEquiv]
  ring

lemma matIdx_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h : matIdx i₁ j₁ = matIdx i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h' := (matIdxEquiv n).injective h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

lemma boolToZ2_f2MM_eq_sum (n : ℕ) (x : Fin (n * n + n * n) → ZMod 2) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (x k)) (matIdx i j)) =
      ∑ r : Fin n,
        x (Fin.castAdd (n * n) (matIdx i r)) * x (Fin.natAdd (n * n) (matIdx r j)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.1 * n + j.1) % n = j.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, list_finRange_map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 2
  · apply Fin.ext; simp only [Fin.val_castAdd, matIdx_val, hdiv]
  · apply Fin.ext; simp only [Fin.val_natAdd, matIdx_val, hmod]

/-- Flatten a matrix to `Fin (n * n) → 𝔽₂` via `matIdxEquiv n`. -/
def matFlattenEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) ≃ₗ[ZMod 2] (Fin (n * n) → ZMod 2) where
  toFun A idx := let p := (matIdxEquiv n).symm idx; A p.1 p.2
  invFun v i j := v (matIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    simp [matIdx]
  right_inv v := by
    funext idx
    simp [matIdx]

/-- Linear equivalence packing `(A, B)` into `Fin (n * n + n * n) → 𝔽₂`. -/
def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) where
  toFun p idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl k => matFlattenEquiv n p.1 k
    | Sum.inr k => matFlattenEquiv n p.2 k
  invFun x :=
    ((matFlattenEquiv n).symm (fun k => x (Fin.castAdd (n * n) k)),
     (matFlattenEquiv n).symm (fun k => x (Fin.natAdd (n * n) k)))
  map_add' p q := by
    funext idx
    simp only [Pi.add_apply]
    cases finSumFinEquiv.symm idx <;> simp [map_add]
  map_smul' c p := by
    funext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases finSumFinEquiv.symm idx <;> simp [map_smul]
  left_inv p := by
    rcases p with ⟨A, B⟩
    have hL : ∀ k : Fin (n * n),
        finSumFinEquiv.symm (Fin.castAdd (n * n) k) = Sum.inl k := fun k => by
      rw [← finSumFinEquiv_apply_left (m := n * n) (n := n * n), Equiv.symm_apply_apply]
    have hR : ∀ k : Fin (n * n),
        finSumFinEquiv.symm (Fin.natAdd (n * n) k) = Sum.inr k := fun k => by
      rw [← finSumFinEquiv_apply_right (m := n * n) (n := n * n), Equiv.symm_apply_apply]
    apply Prod.ext
    · ext i j
      change (match finSumFinEquiv.symm (Fin.castAdd (n * n) (matIdx i j)) with
        | Sum.inl k => matFlattenEquiv n A k
        | Sum.inr k => matFlattenEquiv n B k) = A i j
      rw [hL]
      exact congrFun (congrFun ((matFlattenEquiv n).left_inv A) i) j
    · ext i j
      change (match finSumFinEquiv.symm (Fin.natAdd (n * n) (matIdx i j)) with
        | Sum.inl k => matFlattenEquiv n A k
        | Sum.inr k => matFlattenEquiv n B k) = B i j
      rw [hR]
      exact congrFun (congrFun ((matFlattenEquiv n).left_inv B) i) j
  right_inv x := by
    funext idx
    cases h : finSumFinEquiv.symm idx with
    | inl k =>
        have hidx : idx = Fin.castAdd (n * n) k := by
          have h1 := congrArg finSumFinEquiv h
          rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at h1
          exact h1
        rw [hidx]
        have hL : finSumFinEquiv.symm (Fin.castAdd (n * n) k) = Sum.inl k := by
          rw [← finSumFinEquiv_apply_left (m := n * n) (n := n * n), Equiv.symm_apply_apply]
        change (match finSumFinEquiv.symm (Fin.castAdd (n * n) k) with
          | Sum.inl k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.castAdd (n * n) r))) k
          | Sum.inr k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.natAdd (n * n) r))) k) =
          x (Fin.castAdd (n * n) k)
        rw [hL, LinearEquiv.apply_symm_apply]
    | inr k =>
        have hidx : idx = Fin.natAdd (n * n) k := by
          have h1 := congrArg finSumFinEquiv h
          rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at h1
          exact h1
        rw [hidx]
        have hR : finSumFinEquiv.symm (Fin.natAdd (n * n) k) = Sum.inr k := by
          rw [← finSumFinEquiv_apply_right (m := n * n) (n := n * n), Equiv.symm_apply_apply]
        change (match finSumFinEquiv.symm (Fin.natAdd (n * n) k) with
          | Sum.inl k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.castAdd (n * n) r))) k
          | Sum.inr k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.natAdd (n * n) r))) k) =
          x (Fin.natAdd (n * n) k)
        rw [hR]
        exact congrFun ((matFlattenEquiv n).apply_symm_apply (fun r => x (Fin.natAdd (n * n) r))) k

lemma packMatPair_castAdd {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    packMatPair n (A, B) (Fin.castAdd (n * n) (matIdx i j)) = A i j := by
  have hL : finSumFinEquiv.symm (Fin.castAdd (n * n) (matIdx i j)) = Sum.inl (matIdx i j) := by
    rw [← finSumFinEquiv_apply_left (m := n * n) (n := n * n), Equiv.symm_apply_apply]
  change (match finSumFinEquiv.symm (Fin.castAdd (n * n) (matIdx i j)) with
    | Sum.inl k => matFlattenEquiv n A k
    | Sum.inr k => matFlattenEquiv n B k) = A i j
  rw [hL]
  exact congrFun (congrFun ((matFlattenEquiv n).left_inv A) i) j

lemma packMatPair_natAdd {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    packMatPair n (A, B) (Fin.natAdd (n * n) (matIdx i j)) = B i j := by
  have hR : finSumFinEquiv.symm (Fin.natAdd (n * n) (matIdx i j)) = Sum.inr (matIdx i j) := by
    rw [← finSumFinEquiv_apply_right (m := n * n) (n := n * n), Equiv.symm_apply_apply]
  change (match finSumFinEquiv.symm (Fin.natAdd (n * n) (matIdx i j)) with
    | Sum.inl k => matFlattenEquiv n A k
    | Sum.inr k => matFlattenEquiv n B k) = B i j
  rw [hR]
  exact congrFun (congrFun ((matFlattenEquiv n).left_inv B) i) j

lemma boolToZ2_f2MM_packMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (packMatPair n (A, B) k)) (matIdx i j)) = (A * B) i j := by
  rw [boolToZ2_f2MM_eq_sum]
  simp only [packMatPair_castAdd, packMatPair_natAdd, Matrix.mul_apply]

/-! ### 1.3 Formal Bilinear Tensor Rank `R_{𝔽₂}(⟨n, n, n⟩)` -/

/-- A formal bilinear tensor decomposition of `⟨n, n, n⟩` over `𝔽₂` of rank `R`. -/
structure F2MMBilinearDecomp (n R : ℕ) : Type where
  U : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  V : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  W : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  spec : ∀ i j a b c d : Fin n,
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Formal bilinear tensor rank `R_{𝔽₂}(⟨n, n, n⟩)` of `n × n` matrix multiplication over `𝔽₂`. -/
noncomputable def f2MMTensorRank (n : ℕ) : ℕ :=
  sInf { R : ℕ | Nonempty (F2MMBilinearDecomp n R) }

lemma f2MMTensorRank_le_of_decomp {n R : ℕ} (D : F2MMBilinearDecomp n R) :
    f2MMTensorRank n ≤ R :=
  Nat.sInf_le ⟨D⟩

/-- Standard schoolbook bilinear decomposition of `⟨n, n, n⟩` of rank `n^3` (certifying nonemptiness). -/
def f2MMBilinearDecomp_schoolbook (n : ℕ) : F2MMBilinearDecomp n (n * n * n) :=
  let e : Fin (n * n * n) ≃ Fin n × Fin n × Fin n :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin n)))).trans
      (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))
  { U := fun t a b => if a = (e t).1 ∧ b = (e t).2.1 then 1 else 0
    V := fun t c d => if c = (e t).2.1 ∧ d = (e t).2.2 then 1 else 0
    W := fun t i j => if i = (e t).1 ∧ j = (e t).2.2 then 1 else 0
    spec := fun i j a b c d => by
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (e.symm (i, b, d))]
        · simp
        · intro t _ ht
          have hne : e t ≠ (i, b, d) := fun heq => ht (by rw [← heq, Equiv.symm_apply_apply])
          by_cases h1 : i = (e t).1 ∧ b = (e t).2.1
          · by_cases h2 : b = (e t).2.1 ∧ d = (e t).2.2
            · exact absurd (Prod.ext h1.1.symm (Prod.ext h1.2.symm h2.2.symm)) hne
            · simp [h2]
          · simp [h1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h1 : a = (e t).1 ∧ b = (e t).2.1
        · by_cases h2 : c = (e t).2.1 ∧ d = (e t).2.2
          · by_cases h3 : i = (e t).1 ∧ j = (e t).2.2
            · exact absurd ⟨h3.1.trans h1.1.symm, h1.2.trans h2.1.symm, h2.2.trans h3.2.symm⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

/-- **Monotonicity of `f2MMTensorRank`:** if `k₁ ≤ k₂`, then `R_{𝔽₂}(MM_{k₁}) ≤ R_{𝔽₂}(MM_{k₂})`. -/
theorem f2MMTensorRank_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    f2MMTensorRank k₁ ≤ f2MMTensorRank k₂ := by
  have hne : { R : ℕ | Nonempty (F2MMBilinearDecomp k₂ R) }.Nonempty :=
    ⟨k₂ * k₂ * k₂, ⟨f2MMBilinearDecomp_schoolbook k₂⟩⟩
  have hmem : Nonempty (F2MMBilinearDecomp k₂ (f2MMTensorRank k₂)) := Nat.sInf_mem hne
  rcases hmem with ⟨D⟩
  let D' : F2MMBilinearDecomp k₁ (f2MMTensorRank k₂) :=
    { U := fun t a b => D.U t (Fin.castLE hle a) (Fin.castLE hle b)
      V := fun t c d => D.V t (Fin.castLE hle c) (Fin.castLE hle d)
      W := fun t i j => D.W t (Fin.castLE hle i) (Fin.castLE hle j)
      spec := fun i j a b c d => by
        have hspec := D.spec (Fin.castLE hle i) (Fin.castLE hle j)
          (Fin.castLE hle a) (Fin.castLE hle b) (Fin.castLE hle c) (Fin.castLE hle d)
        rw [hspec]
        by_cases h : i = a ∧ b = c ∧ d = j <;> simp [h, Fin.castLE_inj] }
  exact f2MMTensorRank_le_of_decomp D'

/-! ### 1.4 Iterated Discrete Derivatives, `IsDegLe d`, and `polarForm` -/

/-- Discrete directional derivative over `𝔽₂`. -/
def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

/-- Iterated discrete derivative along a tuple of `k` directions. -/
def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, v, f => f2Deriv (v 0) (f2DerivIter (Fin.tail v) f)

/-- Semantic Boolean degree `≤ d`: all `(d + 1)`-th discrete derivatives vanish. -/
def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ v : Fin (d + 1) → E, f2DerivIter v f = 0

/-- Every wire of an `MCProgram` has semantic Boolean degree `≤ d`. -/
def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

/-- Alternating bilinear polar form of `f : E → 𝔽₂`. -/
def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

/-- Symplectic polar matrix of `f : (Fin N → 𝔽₂) → 𝔽₂`. -/
def polarMatrix {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  fun i j => polarForm f (Pi.single i 1) (Pi.single j 1)

lemma f2Deriv_zero {E : Type*} [AddCommGroup E] (a : E) :
    f2Deriv a (0 : E → ZMod 2) = 0 := by
  funext x; simp [f2Deriv]

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ : E => c) = 0 := by
  funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by
  funext x; simp only [f2Deriv, Pi.add_apply]; ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by
  funext x; simp only [f2Deriv]; ring

lemma f2Deriv_comm {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) :
    f2Deriv a (f2Deriv b f) = f2Deriv b (f2Deriv a f) := by
  funext x
  simp only [f2Deriv]
  have h : x + a + b = x + b + a := by abel
  rw [h]
  ring

lemma f2Deriv_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (a : E) (L : E →ₗ[ZMod 2] ZMod 2) :
    f2Deriv a L = fun _ => L a := by
  funext x
  simp only [f2Deriv, map_add]
  calc L x + L a + L x = (L x + L x) + L a := by ring
    _ = L a := by rw [zmod2_add_self, zero_add]

lemma f2Deriv_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) (a : E') (f : E → ZMod 2) :
    f2Deriv a (fun x => f (Φ x + s)) = fun x => f2Deriv (Φ a) f (Φ x + s) := by
  funext x; simp only [f2Deriv, map_add]; congr 2; abel

lemma f2Deriv_mul {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (fun x => f x * g x) =
      (fun x => f (x + a) * f2Deriv a g x) + (fun x => f2Deriv a f x * g x) := by
  funext x
  simp only [f2Deriv, Pi.add_apply]
  calc f (x + a) * g (x + a) + f x * g x
      = f (x + a) * g (x + a) + (f (x + a) * g x + f (x + a) * g x) + f x * g x := by
          rw [zmod2_add_self, add_zero]
    _ = f (x + a) * (g (x + a) + g x) + (f (x + a) + f x) * g x := by ring

lemma f2DerivIter_zero {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (v : Fin k → E), f2DerivIter v (0 : E → ZMod 2) = 0
  | 0, _ => rfl
  | _ + 1, v => by simp only [f2DerivIter, f2DerivIter_zero (Fin.tail v), f2Deriv_zero]

lemma f2DerivIter_add {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (v : Fin k → E) (f g : E → ZMod 2),
      f2DerivIter v (f + g) = f2DerivIter v f + f2DerivIter v g
  | 0, _, _, _ => rfl
  | _ + 1, v, f, g => by
      simp only [f2DerivIter, f2DerivIter_add (Fin.tail v) f g, f2Deriv_add]

lemma f2DerivIter_smul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (v : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter v (fun x => c * f x) = fun x => c * f2DerivIter v f x
  | 0, _, _, _ => rfl
  | _ + 1, v, c, f => by
      simp only [f2DerivIter, f2DerivIter_smul (Fin.tail v) c f, f2Deriv_smul]

lemma f2Deriv_f2DerivIter_comm {E : Type*} [AddCommGroup E] (a : E) :
    ∀ {k : ℕ} (v : Fin k → E) (f : E → ZMod 2),
      f2Deriv a (f2DerivIter v f) = f2DerivIter v (f2Deriv a f)
  | 0, _, _ => rfl
  | _ + 1, v, f => by
      simp only [f2DerivIter]
      rw [f2Deriv_comm, f2Deriv_f2DerivIter_comm a (Fin.tail v) f]

lemma f2DerivIter_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) :
    ∀ {k : ℕ} (v : Fin k → E') (f : E → ZMod 2),
      f2DerivIter v (fun x => f (Φ x + s)) =
        fun x => f2DerivIter (fun i => Φ (v i)) f (Φ x + s)
  | 0, _, _ => rfl
  | _ + 1, v, f => by
      simp only [f2DerivIter]
      rw [f2DerivIter_comp_affine Φ s (Fin.tail v) f, f2Deriv_comp_affine]
      rfl

lemma f2DerivIter_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) {k : ℕ} (v : Fin k → E') (f : E → ZMod 2) :
    f2DerivIter v (fun x => f (Φ x)) = fun x => f2DerivIter (fun i => Φ (v i)) f (Φ x) := by
  simpa using f2DerivIter_comp_affine Φ 0 v f

lemma isDegLe_succ_iff {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2} :
    IsDegLe (d + 1) f ↔ ∀ a : E, IsDegLe d (f2Deriv a f) := by
  constructor
  · intro hf a w
    rw [← f2Deriv_f2DerivIter_comm]
    have h := hf (Fin.cons a w)
    simpa [f2DerivIter] using h
  · intro hf v
    change f2Deriv (v 0) (f2DerivIter (Fin.tail v) f) = 0
    rw [f2Deriv_f2DerivIter_comm]
    exact hf (v 0) (Fin.tail v)

lemma isDegLe_zero_of_const {E : Type*} [AddCommGroup E] (c : ZMod 2) :
    IsDegLe 0 (fun _ : E => c) := by
  intro v; exact f2Deriv_const (v 0) c

lemma isDegLe_succ {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe (d + 1) f := by
  intro v
  change f2Deriv (v 0) (f2DerivIter (Fin.tail v) f) = 0
  rw [hf (Fin.tail v), f2Deriv_zero]

lemma isDegLe_mono {E : Type*} [AddCommGroup E] {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {f : E → ZMod 2} (hf : IsDegLe d₁ f) : IsDegLe d₂ f := by
  induction hle with
  | refl => exact hf
  | step _ ih => exact isDegLe_succ ih

lemma isDegLe_const {E : Type*} [AddCommGroup E] (d : ℕ) (c : ZMod 2) :
    IsDegLe d (fun _ : E => c) :=
  isDegLe_mono (Nat.zero_le d) (isDegLe_zero_of_const c)

lemma isDegLe_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (d : ℕ) (hd : 1 ≤ d) (L : E →ₗ[ZMod 2] ZMod 2) :
    IsDegLe d L := by
  refine isDegLe_mono hd ?_
  intro v
  simp only [f2DerivIter, f2Deriv_linear, f2Deriv_const]

lemma isDegLe_add {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (f + g) := by
  intro v
  rw [f2DerivIter_add, hf v, hg v, add_zero]

lemma isDegLe_smul {E : Type*} [AddCommGroup E] {d : ℕ} (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe d (fun x => c * f x) := by
  intro v
  rw [f2DerivIter_smul, hf v]
  funext x; simp

lemma isDegLe_sum {E ι : Type*} [AddCommGroup E] {d : ℕ} (s : Finset ι)
    (f : ι → E → ZMod 2) (hf : ∀ i ∈ s, IsDegLe d (f i)) :
    IsDegLe d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_const (E := E) d 0
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [h1]
      exact isDegLe_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isDegLe_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E' →ₗ[ZMod 2] E) (s : E) {f : E → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun x => f (Φ x + s)) := by
  intro v
  rw [f2DerivIter_comp_affine Φ s v f, hf (fun i => Φ (v i))]
  rfl

lemma isDegLe_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E' →ₗ[ZMod 2] E) {f : E → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun x => f (Φ x)) := by
  simpa using isDegLe_comp_affine Φ 0 hf

lemma isDegLe_translate {E : Type*} [AddCommGroup E] {d : ℕ} (a : E)
    {f : E → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun x => f (x + a)) := by
  have htr : ∀ {k : ℕ} (v : Fin k → E) (g : E → ZMod 2),
      f2DerivIter v (fun x => g (x + a)) = fun x => f2DerivIter v g (x + a) := by
    intro k v g
    induction k with
    | zero => rfl
    | succ k ih =>
        change f2Deriv (v 0) (f2DerivIter (Fin.tail v) (fun x => g (x + a))) =
          fun x => f2Deriv (v 0) (f2DerivIter (Fin.tail v) g) (x + a)
        rw [ih (Fin.tail v)]
        funext x; simp only [f2Deriv]
        have h : x + v 0 + a = x + a + v 0 := by abel
        rw [h]
  intro v
  rw [htr v f, hf v]
  rfl

/-- Degree subadditivity under pointwise product: `deg(f) ≤ d₁ ∧ deg(g) ≤ d₂ → deg(f * g) ≤ d₁ + d₂`. -/
lemma isDegLe_mul {E : Type*} [AddCommGroup E] :
    ∀ {d₁ d₂ : ℕ} {f g : E → ZMod 2},
      IsDegLe d₁ f → IsDegLe d₂ g → IsDegLe (d₁ + d₂) (fun x => f x * g x)
  | 0, d₂, f, g, hf, hg => by
      have hconst : ∀ x, f x = f 0 := fun x => by
        have h := congrFun (hf ![x]) 0
        change f (0 + x) + f 0 = 0 at h
        rw [zero_add] at h
        calc f x = (f x + f 0) + f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = f 0 := by rw [h, zero_add]
      have heq : (fun x => f x * g x) = (fun x => f 0 * g x) := funext fun x => by rw [hconst x]
      rw [heq, zero_add]
      exact isDegLe_smul (f 0) hg
  | d₁ + 1, 0, f, g, hf, hg => by
      have hcomm : (fun x => f x * g x) = (fun x => g x * f x) := funext fun x => mul_comm _ _
      rw [hcomm, add_zero]
      have h0 := isDegLe_mul (d₁ := 0) (d₂ := d₁ + 1) hg hf
      simpa using h0
  | d₁ + 1, d₂ + 1, f, g, hf, hg => by
      have hsum : d₁ + 1 + (d₂ + 1) = (d₁ + d₂ + 1) + 1 := by omega
      rw [hsum, isDegLe_succ_iff]
      intro a
      rw [f2Deriv_mul]
      have h1 : IsDegLe (d₁ + 1 + d₂) (fun x => f (x + a) * f2Deriv a g x) :=
        isDegLe_mul (isDegLe_translate a hf) (isDegLe_succ_iff.mp hg a)
      have h2 : IsDegLe (d₁ + (d₂ + 1)) (fun x => f2Deriv a f x * g x) :=
        isDegLe_mul (isDegLe_succ_iff.mp hf a) hg
      have h1' : IsDegLe (d₁ + d₂ + 1) (fun x => f (x + a) * f2Deriv a g x) := by
        simpa [Nat.add_right_comm] using h1
      have h2' : IsDegLe (d₁ + d₂ + 1) (fun x => f2Deriv a f x * g x) := by
        simpa [Nat.add_assoc] using h2
      exact isDegLe_add h1' h2'

/-- The `𝔽₂`-subspace of Boolean functions on `E` of algebraic degree `≤ d`. -/
def degLeSubmodule (E : Type*) [AddCommGroup E] (d : ℕ) : Submodule (ZMod 2) (E → ZMod 2) where
  carrier := { f | IsDegLe d f }
  zero_mem' := isDegLe_const (E := E) d 0
  add_mem' hf hg := isDegLe_add hf hg
  smul_mem' c _ hf := isDegLe_smul c hf

/-- Coordinate-free dimension `t_d` of the span of all program wires modulo degree `≤ d`.
For `d = 2` and a degree-`≤ 3` program, this is the exact dimension `t` of the span of
all cubic wire parts. -/
noncomputable def degQuotDim {N m : ℕ} (P : MCProgram N m) (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule (Fin N → ZMod 2) d) (P.wireZ2 i)))

/-- Dimension `t` of the span of cubic parts of all wires in `P`. -/
noncomputable abbrev cubicSpanDim {N m : ℕ} (P : MCProgram N m) : ℕ := degQuotDim P 2


/-! ### 2.1 Entrywise Matrix Duality over `𝔽₂` -/

/-- Entrywise Frobenius dot product on `n × n` matrices over `𝔽₂`. -/
def matDot {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * A i j

lemma matDot_comm {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M A = matDot A M := by
  unfold matDot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matDot_transpose {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot Mᵀ Aᵀ = matDot M A := by
  unfold matDot
  rw [Finset.sum_comm]
  rfl

lemma matDot_add_left {n : ℕ} (M₁ M₂ A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot (M₁ + M₂) A = matDot M₁ A + matDot M₂ A := by
  unfold matDot
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma matDot_add_right {n : ℕ} (M A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M (A₁ + A₂) = matDot M A₁ + matDot M A₂ := by
  rw [matDot_comm, matDot_add_left, matDot_comm A₁ M, matDot_comm A₂ M]

lemma matDot_smul_left {n : ℕ} (c : ZMod 2) (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot (c • M) A = c * matDot M A := by
  unfold matDot
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma matDot_smul_right {n : ℕ} (c : ZMod 2) (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M (c • A) = c * matDot M A := by
  rw [matDot_comm, matDot_smul_left, matDot_comm]

lemma matDot_outer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (u v : Fin n → ZMod 2) :
    matDot M (Matrix.of fun i j => u i * v j) = dotProduct (Mᵀ.mulVec u) v := by
  unfold matDot dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Orthogonal complement of a vector subspace `W ≤ (Fin n → 𝔽₂)` under `dotProduct`. -/
def vecPerp {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { x | ∀ w ∈ W, dotProduct w x = 0 }
  zero_mem' w _ := by simp [dotProduct]
  add_mem' hx hy w hw := by rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  smul_mem' c x hx w hw := by rw [dotProduct_smul, hx w hw, smul_zero]

/-- Orthogonal complement of a matrix subspace `H ≤ Matrix (Fin n) (Fin n) 𝔽₂` under `matDot`. -/
def matPerp {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { A | ∀ M ∈ H, matDot M A = 0 }
  zero_mem' M _ := by unfold matDot; simp
  add_mem' h1 h2 M hM := by rw [matDot_add_right, h1 M hM, h2 M hM, add_zero]
  smul_mem' c A hA M hM := by rw [matDot_smul_right, hA M hM, mul_zero]

/-- Canonical computable self-duality isomorphism `(Fin n → 𝔽₂) ≃ₗ Dual 𝔽₂ (Fin n → 𝔽₂)`. -/
def vecDotToDual (n : ℕ) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun x :=
    { toFun := fun y => dotProduct x y
      map_add' := fun y₁ y₂ => dotProduct_add x y₁ y₂
      map_smul' := fun c y => by simp [dotProduct_smul] }
  invFun φ i := φ (Pi.single i 1)
  map_add' x₁ x₂ := LinearMap.ext fun y => add_dotProduct x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y => by simp [smul_dotProduct]
  left_inv x := by
    funext i
    simp [dotProduct, Pi.single_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro y
    have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ZMod 2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    simp [dotProduct, mul_comm]

lemma vecDotToDual_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    vecDotToDual n x y = dotProduct x y := rfl

lemma finrank_vecPerp_add {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (vecPerp W) + Module.finrank (ZMod 2) W = n := by
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun := fun x => (vecDotToDual n x).comp W.subtype
      map_add' := fun x₁ x₂ => LinearMap.ext fun w => by simp [vecDotToDual_apply]
      map_smul' := fun c x => LinearMap.ext fun w => by simp [vecDotToDual_apply] }
  have hker : LinearMap.ker Φ = vecPerp W := by
    ext x
    simp only [LinearMap.mem_ker, vecPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hx w hw
      have h1 := LinearMap.congr_fun hx ⟨w, hw⟩
      simpa [Φ, vecDotToDual_apply, dotProduct_comm] using h1
    · intro hx
      exact LinearMap.ext fun ⟨w, hw⟩ => by
        simpa [Φ, vecDotToDual_apply, dotProduct_comm] using hx w hw
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    let ψ' : Module.Dual (ZMod 2) (Fin n → ZMod 2) := ψ.comp π
    refine ⟨(vecDotToDual n).symm ψ', LinearMap.ext fun ⟨w, hw⟩ => ?_⟩
    have h1 := LinearMap.congr_fun ((vecDotToDual n).apply_symm_apply ψ') w
    have h2 : π w = ⟨w, hw⟩ := LinearMap.congr_fun hπ ⟨w, hw⟩
    change vecDotToDual n ((vecDotToDual n).symm ψ') w = ψ ⟨w, hw⟩
    rw [h1]
    simp [ψ', h2]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrk
  omega

lemma vecPerp_vecPerp {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    vecPerp (vecPerp W) = W := by
  have hle : W ≤ vecPerp (vecPerp W) := by
    intro w hw x hx
    rw [dotProduct_comm]
    exact hx w hw
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := finrank_vecPerp_add W
  have h2 := finrank_vecPerp_add (vecPerp W)
  omega

lemma matDot_eq_dotProduct_flatten {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M A = dotProduct (matFlattenEquiv n M) (matFlattenEquiv n A) := by
  unfold matDot dotProduct
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (matIdxEquiv n)]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  have h1 : matFlattenEquiv n M (matIdx i j) = M i j :=
    congrFun (congrFun ((matFlattenEquiv n).left_inv M) i) j
  have h2 : matFlattenEquiv n A (matIdx i j) = A i j :=
    congrFun (congrFun ((matFlattenEquiv n).left_inv A) i) j
  change M i j * A i j = matFlattenEquiv n M (matIdx i j) * matFlattenEquiv n A (matIdx i j)
  rw [h1, h2]

lemma finrank_matPerp_add {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    Module.finrank (ZMod 2) (matPerp H) + Module.finrank (ZMod 2) H = n * n := by
  have hmap : (matPerp H).map (matFlattenEquiv n).toLinearMap =
      vecPerp (H.map (matFlattenEquiv n).toLinearMap) := by
    ext v
    simp only [Submodule.mem_map, vecPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, matPerp]
    constructor
    · rintro ⟨A, hA, rfl⟩ w ⟨M, hM, rfl⟩
      change dotProduct (matFlattenEquiv n M) (matFlattenEquiv n A) = 0
      rw [← matDot_eq_dotProduct_flatten]
      exact hA M hM
    · intro hv
      refine ⟨(matFlattenEquiv n).symm v, fun M hM => ?_, (matFlattenEquiv n).apply_symm_apply v⟩
      rw [matDot_eq_dotProduct_flatten, (matFlattenEquiv n).apply_symm_apply]
      exact hv (matFlattenEquiv n M) ⟨M, hM, rfl⟩
  have h1 : Module.finrank (ZMod 2) (matPerp H) =
      Module.finrank (ZMod 2) (vecPerp (H.map (matFlattenEquiv n).toLinearMap)) := by
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq (matFlattenEquiv n) (matPerp H)).symm
  have h2 : Module.finrank (ZMod 2) H =
      Module.finrank (ZMod 2) (H.map (matFlattenEquiv n).toLinearMap) :=
    (LinearEquiv.finrank_map_eq (matFlattenEquiv n) H).symm
  rw [h1, h2]
  exact finrank_vecPerp_add (H.map (matFlattenEquiv n).toLinearMap)

lemma matPerp_matPerp {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    matPerp (matPerp H) = H := by
  have hle : H ≤ matPerp (matPerp H) := by
    intro M hM A hA
    rw [matDot_comm]
    exact hA M hM
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := finrank_matPerp_add H
  have h2 := finrank_matPerp_add (matPerp H)
  omega

lemma matPerp_inf {n : ℕ} (H₁ H₂ : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    matPerp (H₁ ⊓ H₂) = matPerp H₁ ⊔ matPerp H₂ := by
  have hle : matPerp H₁ ⊔ matPerp H₂ ≤ matPerp (H₁ ⊓ H₂) := by
    refine sup_le ?_ ?_
    · intro A hA M hM; exact hA M hM.1
    · intro A hA M hM; exact hA M hM.2
  have hsup_perp : matPerp H₁ ⊓ matPerp H₂ = matPerp (H₁ ⊔ H₂) := by
    ext A
    simp only [Submodule.mem_inf, matPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ M hM
      rw [Submodule.mem_sup] at hM
      rcases hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
      rw [matDot_add_left, h1 M₁ hM₁, h2 M₂ hM₂, add_zero]
    · intro h
      exact ⟨fun M hM => h M (Submodule.mem_sup_left hM),
             fun M hM => h M (Submodule.mem_sup_right hM)⟩
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (matPerp H₁) (matPerp H₂)
  have hdim_H := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  have hp1 := finrank_matPerp_add H₁
  have hp2 := finrank_matPerp_add H₂
  have hp_sup := finrank_matPerp_add (H₁ ⊔ H₂)
  have hp_inf := finrank_matPerp_add (H₁ ⊓ H₂)
  rw [hsup_perp] at hdim_sup
  omega


/-- Matrices whose columns all lie in `U ≤ 𝔽₂^n` (i.e. `U ⊗ 𝔽₂^n`). -/
def corrSubspace {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { C | ∀ j : Fin n, (fun i => C i j) ∈ U }
  zero_mem' _ := U.zero_mem
  add_mem' h1 h2 j := U.add_mem (h1 j) (h2 j)
  smul_mem' c _ h j := U.smul_mem c (h j)

/-- Matrices whose rows all lie in `V ≤ 𝔽₂^n` (i.e. `𝔽₂^n ⊗ V`). -/
def dataSubspace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { A | ∀ i : Fin n, A i ∈ V }
  zero_mem' _ := V.zero_mem
  add_mem' h1 h2 i := V.add_mem (h1 i) (h2 i)
  smul_mem' c _ h i := V.smul_mem c (h i)

lemma mem_matPerp_corrSubspace_iff {n : ℕ}
    (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M ∈ matPerp (corrSubspace U) ↔ ∀ x ∈ U, Mᵀ.mulVec x = 0 := by
  constructor
  · intro hM x hx
    funext j
    let C : Matrix (Fin n) (Fin n) (ZMod 2) :=
      Matrix.of fun i c => x i * Pi.single (M := fun _ => ZMod 2) j (1 : ZMod 2) c
    have hC : C ∈ corrSubspace U := by
      intro c
      by_cases hcj : c = j
      · subst hcj
        simpa [C] using hx
      · have hz : (fun i => C i c) = 0 := by
          funext i; simp [C, Pi.single_eq_of_ne hcj]
        rw [hz]; exact U.zero_mem
    have hdot := hM C hC
    rw [matDot_comm, matDot_outer] at hdot
    simpa [dotProduct, Pi.single_apply] using hdot
  · intro hM C hC
    unfold matDot
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun (hM (fun i => C i j) (hC j)) j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _


lemma mul_corrSubspace_eq_zero {n k : ℕ}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {P : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hP : ∀ i : Fin k, P i ∈ vecPerp U)
    {C : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hC : C ∈ corrSubspace U) :
    P * C = 0 := by
  ext i j
  have h := hP i (fun r => C r j) (hC j)
  simpa [Matrix.mul_apply, dotProduct, mul_comm] using h


/-! ### 3.1 Polar Form Algebra & Quadratic Polynomial Representation -/

/-- Coordinate linear functional on `Fin N → 𝔽₂`. -/
def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pi_eq_sum_single {N : ℕ} (x : Fin N → ZMod 2) :
    x = ∑ i : Fin N, x i • Pi.single i (1 : ZMod 2) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma f2Deriv_two_eq {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b f) x = f (x + a + b) + f (x + a) + f (x + b) + f x := by
  simp only [f2Deriv]
  have h : x + a + b = x + b + a := by abel
  rw [h]; ring

lemma f2Deriv_three_eq {E : Type*} [AddCommGroup E] (a b c : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b (f2Deriv c f)) x =
      f (x + a + b + c) + f (x + a + b) + f (x + a + c) + f (x + b + c) +
      f (x + a) + f (x + b) + f (x + c) + f x := by
  simp only [f2Deriv]
  have h1 : x + a + b + c = x + c + b + a := by abel
  have h2 : x + a + b = x + b + a := by abel
  have h3 : x + a + c = x + c + a := by abel
  have h4 : x + b + c = x + c + b := by abel
  rw [h1, h2, h3, h4]; ring

lemma isDegLe_two_apply {E : Type*} [AddCommGroup E] {f : E → ZMod 2}
    (hf : IsDegLe 2 f) (a b c : E) :
    f2Deriv a (f2Deriv b (f2Deriv c f)) = 0 := by
  simpa [f2DerivIter] using hf ![a, b, c]

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  unfold polarForm
  rw [zmod2_vec_add_self]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  unfold polarForm; rw [add_comm x y]; ring

lemma polarForm_zero_left {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (y : E) :
    polarForm f 0 y = 0 := by
  unfold polarForm; rw [zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_right {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x : E) :
    polarForm f x 0 = 0 := by
  rw [polarForm_symm, polarForm_zero_left]

lemma polarForm_add_left {E : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (x₁ x₂ y : E) :
    polarForm f (x₁ + x₂) y = polarForm f x₁ y + polarForm f x₂ y := by
  have h := congrFun (isDegLe_two_apply hf x₁ x₂ y) 0
  rw [f2Deriv_three_eq] at h
  simp only [Pi.zero_apply, zero_add] at h
  unfold polarForm
  have hsum :
      (f (x₁ + x₂ + y) + f (x₁ + x₂) + f y + f 0) +
      (f (x₁ + y) + f x₁ + f y + f 0) +
      (f (x₂ + y) + f x₂ + f y + f 0) =
      f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
      f x₁ + f x₂ + f y + f 0 := by
    calc (f (x₁ + x₂ + y) + f (x₁ + x₂) + f y + f 0) +
          (f (x₁ + y) + f x₁ + f y + f 0) +
          (f (x₂ + y) + f x₂ + f y + f 0)
        = f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
          f x₁ + f x₂ + f y + f 0 + (f y + f y) + (f 0 + f 0) := by ring
      _ = _ := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have hz : polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₂ y) = 0 := by
    unfold polarForm; rw [← add_assoc, hsum, h]
  calc polarForm f (x₁ + x₂) y
      = polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₂ y) +
        (polarForm f x₁ y + polarForm f x₂ y) := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm f x₁ y + polarForm f x₂ y := by rw [hz, zero_add]

lemma polarForm_add_right {E : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (x y₁ y₂ : E) :
    polarForm f x (y₁ + y₂) = polarForm f x y₁ + polarForm f x y₂ := by
  rw [polarForm_symm, polarForm_add_left hf, polarForm_symm f y₁ x, polarForm_symm f y₂ x]

lemma polarForm_smul_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (c : ZMod 2) (x y : E) :
    polarForm f (c • x) y = c * polarForm f x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [polarForm_zero_left]
  · simp

lemma polarForm_smul_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (c : ZMod 2) (x y : E) :
    polarForm f x (c • y) = c * polarForm f x y := by
  rw [polarForm_symm, polarForm_smul_left, polarForm_symm]

lemma polarForm_sum_left {E ι : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (s : Finset ι) (v : ι → E) (y : E) :
    polarForm f (∑ i ∈ s, v i) y = ∑ i ∈ s, polarForm f (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarForm_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, polarForm_add_left hf, ih]

lemma polarForm_sum_right {E ι : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (x : E) (s : Finset ι) (v : ι → E) :
    polarForm f x (∑ i ∈ s, v i) = ∑ i ∈ s, polarForm f x (v i) := by
  rw [polarForm_symm, polarForm_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => polarForm_symm _ _ _

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  unfold polarForm; simp only [Pi.add_apply]; ring

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ => c) x y = 0 := by
  unfold polarForm
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := zmod2_add_self _

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) :
    polarForm L x y = 0 := by
  unfold polarForm; simp only [map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  unfold polarForm; ring

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (f : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, f i z) x y = ∑ i ∈ s, polarForm (f i) x y := by
  unfold polarForm; simp only [← Finset.sum_add_distrib]

lemma polarForm_mul_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L₁ L₂ : E →ₗ[ZMod 2] ZMod 2) (x y : E) :
    polarForm (fun z => L₁ z * L₂ z) x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  unfold polarForm; simp only [map_add, map_zero, mul_zero, add_zero]
  calc (L₁ x + L₁ y) * (L₂ x + L₂ y) + L₁ x * L₂ x + L₁ y * L₂ y
      = L₁ x * L₂ y + L₂ x * L₁ y + (L₁ x * L₂ x + L₁ x * L₂ x) + (L₁ y * L₂ y + L₁ y * L₂ y) := by ring
    _ = L₁ x * L₂ y + L₂ x * L₁ y := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

lemma polarForm_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (f : E → ZMod 2) (x y : E') :
    polarForm (fun z => f (Φ z)) x y = polarForm f (Φ x) (Φ y) := by
  unfold polarForm; simp only [map_add, map_zero]

lemma polarForm_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) {f : E → ZMod 2} (hf : IsDegLe 2 f) (x y : E') :
    polarForm (fun z => f (Φ z + s)) x y = polarForm f (Φ x) (Φ y) := by
  have h := congrFun (isDegLe_two_apply hf s (Φ x) (Φ y)) 0
  rw [f2Deriv_three_eq] at h
  simp only [Pi.zero_apply, zero_add] at h
  have h1 : f (s + Φ x + Φ y) = f (Φ (x + y) + s) := by congr 1; rw [map_add]; abel
  have h2 : f (s + Φ x) = f (Φ x + s) := by congr 1; abel
  have h3 : f (s + Φ y) = f (Φ y + s) := by congr 1; abel
  rw [h1, h2, h3] at h
  unfold polarForm; simp only [map_zero, zero_add]
  have hsum :
      (f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s) +
      (f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0) = 0 := by
    calc _ = f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f (Φ x + Φ y) +
            f s + f (Φ x) + f (Φ y) + f 0 := by ring
      _ = 0 := h
  set A := f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s
  set B := f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0
  calc A = A + (B + B) := by rw [zmod2_add_self, add_zero]
    _ = (A + B) + B := by ring
    _ = B := by rw [hsum, zero_add]

lemma polarForm_eq_sum_polarMatrix {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2} (hf : IsDegLe 2 f)
    (x y : Fin N → ZMod 2) :
    polarForm f x y = ∑ i : Fin N, ∑ j : Fin N, x i * y j * polarMatrix f i j := by
  conv_lhs => rw [pi_eq_sum_single x, pi_eq_sum_single y]
  rw [polarForm_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarForm_sum_right hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarForm_smul_left, polarForm_smul_right]
  unfold polarMatrix; ring

/-- A function `f : E → 𝔽₂` has vanishing `polarForm` iff it is affine `L x + c`. -/
lemma polarForm_eq_zero_iff_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) :
    polarForm f = 0 ↔ ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = L x + c := by
  constructor
  · intro hpf
    let L : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => f x + f 0
        map_add' := fun x y => by
          have h0 : f (x + y) + f x + f y + f 0 = 0 := congrFun (congrFun hpf x) y
          calc f (x + y) + f 0
              = f (x + y) + (f x + f x) + (f y + f y) + (f 0 + f 0) + f 0 := by
                  rw [zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
            _ = (f (x + y) + f x + f y + f 0) + (f x + f 0) + (f y + f 0) := by ring
            _ = (f x + f 0) + (f y + f 0) := by rw [h0, zero_add]
        map_smul' := fun a x => by
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simp [zmod2_add_self]
          · simp }
    refine ⟨L, f 0, fun x => ?_⟩
    change f x = f x + f 0 + f 0
    rw [add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨L, c, hf⟩
    funext x y
    change polarForm f x y = 0
    have heq : f = (fun z => L z) + (fun _ => c) := funext hf
    rw [heq, polarForm_add_fn, polarForm_linear, polarForm_const, add_zero]

/-- Explicit degree-`≤ 2` polynomial decomposition of any `IsDegLe 2 f` on `Fin N → 𝔽₂`. -/
lemma isDegLe_two_eq_quad_add_affine {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 2 f) :
    ∃ (L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∀ x, f x =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          polarMatrix f i j * x i * x j) + L x + c := by
  let Q : (Fin N → ZMod 2) → ZMod 2 := fun x =>
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      polarMatrix f i j * x i * x j
  have hQ_deg : IsDegLe 2 Q := by
    refine isDegLe_sum Finset.univ _ fun i _ => isDegLe_sum _ _ fun j _ => ?_
    have h : (fun x : Fin N → ZMod 2 => polarMatrix f i j * x i * x j) =
        fun x => polarMatrix f i j * (coordLin i x * coordLin j x) := by
      funext x; simp [coordLin, mul_assoc]
    rw [h]
    exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
  have hQ_polar : ∀ a b : Fin N, polarMatrix Q a b = polarMatrix f a b := by
    intro a b
    unfold polarMatrix
    rw [polarForm_sum_fn]
    have hinner : ∀ i : Fin N,
        polarForm (fun x => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            polarMatrix f i j * x i * x j)
          (Pi.single a 1) (Pi.single b 1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          polarMatrix f i j *
            ((Pi.single (M := fun _ => ZMod 2) a (1 : ZMod 2) i) *
             (Pi.single (M := fun _ => ZMod 2) b (1 : ZMod 2) j) +
             (Pi.single (M := fun _ => ZMod 2) a (1 : ZMod 2) j) *
             (Pi.single (M := fun _ => ZMod 2) b (1 : ZMod 2) i)) := by
      intro i
      rw [polarForm_sum_fn]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : (fun x : Fin N → ZMod 2 => polarMatrix f i j * x i * x j) =
          fun x => polarMatrix f i j * (coordLin i x * coordLin j x) := by
        funext x; simp [coordLin, mul_assoc]
      rw [hterm, polarForm_smul_fn, polarForm_mul_linear]; rfl
    simp_rw [hinner]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [ne_of_lt hab, polarMatrix]
        · intro j hj hjb
          have hja : j ≠ a := ne_of_gt (Finset.mem_filter.mp hj).2
          simp [Pi.single_apply, hjb, hja]
        · intro hb; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩) hb
      · intro i _ hia
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases hib : i = b
        · have hjgt : b < j := hib ▸ (Finset.mem_filter.mp hj).2
          have hja : j ≠ a := ne_of_gt (lt_trans hab hjgt)
          simp [Pi.single_apply, hia, hja]
        · simp [Pi.single_apply, hia, hib]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [polarForm_self]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      by_cases hia : i = a
      · subst hia; simp [ne_of_gt hij]
      · simp [Pi.single_apply, hia]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [ne_of_gt hba, polarMatrix, polarForm_symm]
        · intro j hj hja
          have hjb : j ≠ b := ne_of_gt (Finset.mem_filter.mp hj).2
          simp [Pi.single_apply, hja, hjb]
        · intro ha; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hba⟩) ha
      · intro i _ hib
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases hia : i = a
        · have hjgt : a < j := hia ▸ (Finset.mem_filter.mp hj).2
          have hjb : j ≠ b := ne_of_gt (lt_trans hba hjgt)
          simp [Pi.single_apply, hib, hjb]
        · simp [Pi.single_apply, hib, hia]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  have hdiff_pf : polarForm (f + Q) = 0 := by
    funext x y
    change polarForm (f + Q) x y = 0
    rw [polarForm_eq_sum_polarMatrix (isDegLe_add hf hQ_deg)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hij : polarMatrix (f + Q) i j = 0 := by
      unfold polarMatrix
      rw [polarForm_add_fn]
      change polarMatrix f i j + polarMatrix Q i j = 0
      rw [hQ_polar i j, zmod2_add_self]
    rw [hij, mul_zero]
  rcases (polarForm_eq_zero_iff_affine (f + Q)).mp hdiff_pf with ⟨L, c, hLc⟩
  refine ⟨L, c, fun x => ?_⟩
  have hx := hLc x
  simp only [Pi.add_apply] at hx
  calc f x = Q x + (f x + Q x) := by
        calc f x = f x + (Q x + Q x) := by rw [zmod2_add_self, add_zero]
          _ = Q x + (f x + Q x) := by ring
    _ = Q x + L x + c := by rw [hx, add_assoc]

/-! ### 3.2 Purely Linear Symplectic Basis Theorem over `𝔽₂` -/

/-- Pure homogeneous symplectic quadratic form `∑_{k < r} y_{2k} y_{2k+1}` on `𝔽₂^N`. -/
def sympQuad (N r : ℕ) (hr : 2 * r ≤ N) (y : Fin N → ZMod 2) : ZMod 2 :=
  ∑ k : Fin r, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩

lemma sympQuad_isDegLe_two {N r : ℕ} (hr : 2 * r ≤ N) :
    IsDegLe 2 (sympQuad N r hr) := by
  refine isDegLe_sum Finset.univ _ fun k _ => ?_
  exact isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin ⟨2 * k.1, by omega⟩))
    (isDegLe_linear 1 le_rfl (coordLin ⟨2 * k.1 + 1, by omega⟩))

lemma polarForm_sympQuad {N r : ℕ} (hr : 2 * r ≤ N) (x y : Fin N → ZMod 2) :
    polarForm (sympQuad N r hr) x y =
      ∑ k : Fin r, (x ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ +
                    x ⟨2 * k.1 + 1, by omega⟩ * y ⟨2 * k.1, by omega⟩) := by
  unfold sympQuad
  rw [polarForm_sum_fn]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact polarForm_mul_linear (coordLin ⟨2 * k.1, by omega⟩) (coordLin ⟨2 * k.1 + 1, by omega⟩) x y

/-- **Purely Linear Symplectic Basis Theorem:**
Every quadratic Boolean function `f : (Fin N → 𝔽₂) → 𝔽₂` (`IsDegLe 2 f`) is linearly equivalent
(with NO affine shift!) to `sympQuad N r hr y + α y + c` for some `2 * r ≤ N`, linear `α`, and `c`. -/
theorem symplectic_linear_basis :
    ∀ (N : ℕ) (f : (Fin N → ZMod 2) → ZMod 2), IsDegLe 2 f →
      ∃ (r : ℕ) (hr : 2 * r ≤ N) (Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
        (α : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
        ∀ y : Fin N → ZMod 2, f (Φ y) = sympQuad N r hr y + α y + c := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro f hf
      by_cases hpf0 : polarForm f = 0
      · rcases (polarForm_eq_zero_iff_affine f).mp hpf0 with ⟨α, c, hαc⟩
        refine ⟨0, Nat.zero_le N, LinearEquiv.refl (ZMod 2) _, α, c, fun y => ?_⟩
        simp [sympQuad, hαc]
      · -- Find a, b with polarForm f a b = 1
        have hex : ∃ a b : Fin N → ZMod 2, polarForm f a b = 1 := by
          by_contra hall
          push Not at hall
          apply hpf0
          funext a b
          change polarForm f a b = 0
          rcases zmod2_eq_zero_or_one (polarForm f a b) with h0 | h1
          · exact h0
          · exact absurd h1 (hall a b)
        rcases hex with ⟨a, b, hab⟩
        have hba : polarForm f b a = 1 := by rw [polarForm_symm, hab]
        have haa : polarForm f a a = 0 := polarForm_self f a
        have hbb : polarForm f b b = 0 := polarForm_self f b
        -- Symplectic orthogonal complement W = {z | polarForm f a z = 0 ∧ polarForm f b z = 0}
        let π : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun x i => if i = 0 then polarForm f b x else polarForm f a x
            map_add' := fun x₁ x₂ => by
              funext i; simp only [Pi.add_apply]; split_ifs <;> exact polarForm_add_right hf _ _ _
            map_smul' := fun c x => by
              funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              split_ifs <;> exact polarForm_smul_right _ _ _ _ }
        let W : Submodule (ZMod 2) (Fin N → ZMod 2) := LinearMap.ker π
        have hπ_surj : Function.Surjective π := by
          intro v
          refine ⟨v 0 • a + v 1 • b, ?_⟩
          funext i
          fin_cases i
          · simp [π, polarForm_add_right hf, polarForm_smul_right, hbb, hba]
          · simp [π, polarForm_add_right hf, polarForm_smul_right, haa, hab]
        have hW_dim_add : Module.finrank (ZMod 2) W + 2 = N := by
          have hrn := LinearMap.finrank_range_add_finrank_ker π
          rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top,
              Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
          change Module.finrank (ZMod 2) (LinearMap.ker π) + 2 = N
          omega
        have hN2 : 2 ≤ N := by omega
        have hW_dim : Module.finrank (ZMod 2) W = N - 2 := by omega
        let ψ : (Fin (N - 2) → ZMod 2) ≃ₗ[ZMod 2] W :=
          (Module.finBasisOfFinrankEq (ZMod 2) W hW_dim).equivFun.symm
        let f' : (Fin (N - 2) → ZMod 2) → ZMod 2 := fun z => f (ψ z).1
        have hf' : IsDegLe 2 f' := isDegLe_comp_linear (W.subtype.comp ψ.toLinearMap) hf
        obtain ⟨r', hr', Φ', α', c', hΦ'⟩ := ih (N - 2) (by omega) f' hf'
        have hmemW : ∀ x : Fin N → ZMod 2,
            x + polarForm f b x • a + polarForm f a x • b ∈ W := by
          intro x
          rw [LinearMap.mem_ker]
          funext i
          fin_cases i
          · simp [π, polarForm_add_right hf, polarForm_smul_right, hbb, hba, zmod2_add_self]
          · simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
              polarForm_add_right hf, polarForm_smul_right, haa, hab, mul_zero, mul_one,
              add_zero, Pi.zero_apply]
            exact zmod2_add_self _
        have hW_a : ∀ w : W, polarForm f a w.1 = 0 := fun w => by
          have h := congrFun (LinearMap.mem_ker.mp w.2) 1
          exact h
        have hW_b : ∀ w : W, polarForm f b w.1 = 0 := fun w => by
          have h := congrFun (LinearMap.mem_ker.mp w.2) 0
          exact h
        let tailVec : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (N - 2) → ZMod 2) :=
          { toFun := fun y i => y ⟨i.1 + 2, by omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
          { toFun := fun y =>
              y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1
            invFun := fun x j =>
              if h0 : j.1 = 0 then polarForm f b x
              else if h1 : j.1 = 1 then polarForm f a x
              else (Φ'.symm (ψ.symm ⟨x + polarForm f b x • a + polarForm f a x • b, hmemW x⟩))
                ⟨j.1 - 2, by omega⟩
            map_add' := fun y₁ y₂ => by
              simp only [Pi.add_apply, add_smul, map_add, Submodule.coe_add]
              abel
            map_smul' := fun s y => by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, map_smul, Submodule.coe_smul,
                smul_add, RingHom.id_apply]
            left_inv := fun y => by
              funext j
              set x := y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1
              have hbx : polarForm f b x = y ⟨0, by omega⟩ := by
                simp only [x, polarForm_add_right hf, polarForm_smul_right, hba, hbb, hW_b,
                  mul_one, mul_zero, add_zero]
              have hax : polarForm f a x = y ⟨1, by omega⟩ := by
                simp only [x, polarForm_add_right hf, polarForm_smul_right, haa, hab, hW_a,
                  mul_one, mul_zero, zero_add, add_zero]
              dsimp only
              by_cases h0 : j.1 = 0
              · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
                rw [dite_eq_left h0, hj]
                exact hbx
              · by_cases h1 : j.1 = 1
                · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
                  rw [dite_eq_right h0, dite_eq_left h1, hj]
                  exact hax
                · rw [dite_eq_right h0, dite_eq_right h1]
                  have hsub : (⟨x + polarForm f b x • a + polarForm f a x • b, hmemW x⟩ : W) =
                      ψ (Φ' (tailVec y)) := by
                    apply Subtype.ext
                    change x + polarForm f b x • a + polarForm f a x • b = (ψ (Φ' (tailVec y))).1
                    rw [hbx, hax]
                    dsimp only [x]
                    calc y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1 +
                          y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b
                        = (y ⟨0, by omega⟩ • a + y ⟨0, by omega⟩ • a) +
                          (y ⟨1, by omega⟩ • b + y ⟨1, by omega⟩ • b) + (ψ (Φ' (tailVec y))).1 := by abel
                      _ = (ψ (Φ' (tailVec y))).1 := by
                          rw [zmod2_vec_add_self, zmod2_vec_add_self, zero_add, zero_add]
                  rw [hsub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
                  change y ⟨j.1 - 2 + 2, _⟩ = y j
                  congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun x => by
              let z := Φ'.symm (ψ.symm ⟨x + polarForm f b x • a + polarForm f a x • b, hmemW x⟩)
              have htail : tailVec (fun j : Fin N =>
                  if h0 : j.1 = 0 then polarForm f b x
                  else if h1 : j.1 = 1 then polarForm f a x
                  else z ⟨j.1 - 2, by omega⟩) = z := by
                funext i
                change (if h0 : i.1 + 2 = 0 then polarForm f b x
                  else if h1 : i.1 + 2 = 1 then polarForm f a x
                  else z ⟨i.1 + 2 - 2, by omega⟩) = z i
                have h0 : ¬ i.1 + 2 = 0 := by omega
                have h1 : ¬ i.1 + 2 = 1 := by omega
                simp only [h0, h1, ↓reduceDIte]
                exact congrArg z (Fin.ext (Nat.add_sub_cancel i.1 2))
              dsimp only
              rw [htail]
              have hz : (ψ (Φ' z)).1 = x + polarForm f b x • a + polarForm f a x • b := by
                simp only [z, LinearEquiv.apply_symm_apply]
              have h10 : ¬ (1 : ℕ) = 0 := by omega
              simp only [h10, ↓reduceDIte, hz]
              calc polarForm f b x • a + polarForm f a x • b +
                    (x + polarForm f b x • a + polarForm f a x • b)
                  = x + (polarForm f b x • a + polarForm f b x • a) +
                    (polarForm f a x • b + polarForm f a x • b) := by abel
                _ = x := by rw [zmod2_vec_add_self, zmod2_vec_add_self, add_zero, add_zero] }
        -- Check polarForm (f ∘ Φ) = polarForm (sympQuad N (r' + 1) _)
        have hr1 : 2 * (r' + 1) ≤ N := by omega
        have hpf_eq : polarForm (fun y => f (Φ y) + sympQuad N (r' + 1) hr1 y) = 0 := by
          funext y z
          have hfn : (fun y => f (Φ y) + sympQuad N (r' + 1) hr1 y) =
              (fun y => f (Φ y)) + sympQuad N (r' + 1) hr1 := rfl
          change polarForm (fun y => f (Φ y) + sympQuad N (r' + 1) hr1 y) y z = 0
          rw [hfn, polarForm_add_fn, polarForm_sympQuad]
          have hcomp_pf : polarForm (fun y => f (Φ y)) y z = polarForm f (Φ y) (Φ z) :=
            polarForm_comp_linear Φ.toLinearMap f y z
          rw [hcomp_pf]
          have hΦ_pf : polarForm f (Φ y) (Φ z) =
              (y ⟨0, by omega⟩ * z ⟨1, by omega⟩ + y ⟨1, by omega⟩ * z ⟨0, by omega⟩) +
              polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) := by
            change polarForm f
              (y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1)
              (z ⟨0, by omega⟩ • a + z ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec z))).1) = _
            have hWa_symm : ∀ w : W, polarForm f w.1 a = 0 := fun w => by
              rw [polarForm_symm]; exact hW_a w
            have hWb_symm : ∀ w : W, polarForm f w.1 b = 0 := fun w => by
              rw [polarForm_symm]; exact hW_b w
            simp only [polarForm_add_left hf, polarForm_add_right hf,
              polarForm_smul_left, polarForm_smul_right,
              haa, hab, hba, hbb, hW_a, hW_b, hWa_symm, hWb_symm,
              mul_zero, mul_one, zero_add, add_zero]
            have hf'pf : polarForm f (ψ (Φ' (tailVec y))).1 (ψ (Φ' (tailVec z))).1 =
                polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) :=
              (polarForm_comp_linear (W.subtype.comp ψ.toLinearMap) f _ _).symm
            rw [hf'pf]; ring
          have hf'_pf : polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) =
              ∑ k : Fin r', (tailVec y ⟨2 * k.1, by omega⟩ * tailVec z ⟨2 * k.1 + 1, by omega⟩ +
                tailVec y ⟨2 * k.1 + 1, by omega⟩ * tailVec z ⟨2 * k.1, by omega⟩) := by
            have hcomp : polarForm (fun w => f' (Φ' w)) (tailVec y) (tailVec z) =
                polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) :=
              polarForm_comp_linear Φ'.toLinearMap f' (tailVec y) (tailVec z)
            rw [← hcomp]
            have hfn : (fun w => f' (Φ' w)) =
                (sympQuad (N - 2) r' hr' + fun w => α' w) + (fun _ => c') := funext hΦ'
            rw [hfn, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const,
                add_zero, add_zero, polarForm_sympQuad]
          have hsum_split :
              ∑ k : Fin (r' + 1), (y ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩ +
                y ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * k.1, by omega⟩) =
              (y ⟨0, by omega⟩ * z ⟨1, by omega⟩ + y ⟨1, by omega⟩ * z ⟨0, by omega⟩) +
              ∑ k : Fin r', (tailVec y ⟨2 * k.1, by omega⟩ * tailVec z ⟨2 * k.1 + 1, by omega⟩ +
                tailVec y ⟨2 * k.1 + 1, by omega⟩ * tailVec z ⟨2 * k.1, by omega⟩) := by
            rw [Fin.sum_univ_succ]
            congr 1
          rw [hΦ_pf, hf'_pf, hsum_split, zmod2_add_self]
        rcases (polarForm_eq_zero_iff_affine _).mp hpf_eq with ⟨α, c, hαc⟩
        refine ⟨r' + 1, hr1, Φ, α, c, fun y => ?_⟩
        have hy := hαc y
        calc f (Φ y) = sympQuad N (r' + 1) hr1 y + (f (Φ y) + sympQuad N (r' + 1) hr1 y) := by
              calc f (Φ y) = f (Φ y) + (sympQuad N (r' + 1) hr1 y + sympQuad N (r' + 1) hr1 y) := by
                    rw [zmod2_add_self, add_zero]
                _ = _ := by ring
          _ = sympQuad N (r' + 1) hr1 y + α y + c := by rw [hy, add_assoc]

/-! ### 3.3 Fourth Discrete Derivative Coefficient Extraction & Exterior Classification -/

/-- Fourth discrete derivative at `0` along basis directions `e_i, e_j, e_k, e_m`. -/
def deriv4Basis {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) : ZMod 2 :=
  f2DerivIter ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single m 1] f 0

lemma deriv4Basis_eq_zero_of_isDegLe3 {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (i j k m : Fin N) : deriv4Basis f i j k m = 0 := by
  unfold deriv4Basis
  rw [hf ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single m 1]]
  rfl

lemma deriv4Basis_add {N : ℕ} (f g : (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) :
    deriv4Basis (f + g) i j k m = deriv4Basis f i j k m + deriv4Basis g i j k m := by
  unfold deriv4Basis; rw [f2DerivIter_add]; rfl

lemma deriv4Basis_smul {N : ℕ} (c : ZMod 2) (f : (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) :
    deriv4Basis (fun x => c * f x) i j k m = c * deriv4Basis f i j k m := by
  unfold deriv4Basis; rw [f2DerivIter_smul]

lemma deriv4Basis_sum {N : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) :
    deriv4Basis (fun x => ∑ t ∈ s, f t x) i j k m = ∑ t ∈ s, deriv4Basis (f t) i j k m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact deriv4Basis_eq_zero_of_isDegLe3 (isDegLe_const 3 0) i j k m
  | insert a s ha ih =>
      have h1 : (fun x => ∑ t ∈ insert a s, f t x) = f a + (fun x => ∑ t ∈ s, f t x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [h1, deriv4Basis_add, Finset.sum_insert ha, ih]

/-- Exact evaluation of the 4th basis derivative of a 4-variable monomial `y_p y_q y_s y_t`:
for pairwise distinct `i, j, k, m`, it equals `1` iff `{p, q, s, t} = {i, j, k, m}`, else `0`. -/
lemma deriv4Basis_monomial4 {N : ℕ} {i j k m : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (hjk : j ≠ k) (hjm : j ≠ m) (hkm : k ≠ m)
    (p q s t : Fin N) :
    deriv4Basis (fun y : Fin N → ZMod 2 => y p * y q * y s * y t) i j k m =
      if ({p, q, s, t} : Finset (Fin N)) = {i, j, k, m} then 1 else 0 := by
  -- Pull back along linear map ψ : (Fin 4 → 𝔽₂) →ₗ (Fin N → 𝔽₂) sending z ↦ z 0 • e_i + ...
  let ψ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    { toFun := fun z =>
        z 0 • Pi.single i 1 + z 1 • Pi.single j 1 + z 2 • Pi.single k 1 + z 3 • Pi.single m 1
      map_add' := fun z₁ z₂ => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hψ0 : ψ (Pi.single 0 1) = Pi.single i 1 := by simp [ψ]
  have hψ1 : ψ (Pi.single 1 1) = Pi.single j 1 := by simp [ψ]
  have hψ2 : ψ (Pi.single 2 1) = Pi.single k 1 := by simp [ψ]
  have hψ3 : ψ (Pi.single 3 1) = Pi.single m 1 := by simp [ψ]
  let g : (Fin 4 → ZMod 2) → ZMod 2 := fun z => ψ z p * ψ z q * ψ z s * ψ z t
  have hpull : deriv4Basis (fun y : Fin N → ZMod 2 => y p * y q * y s * y t) i j k m =
      deriv4Basis g 0 1 2 3 := by
    unfold deriv4Basis
    have hc := congrFun (f2DerivIter_comp_linear ψ
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]
      (fun y : Fin N → ZMod 2 => y p * y q * y s * y t)) 0
    have hv : (fun r : Fin 4 => ψ (![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] r)) =
        ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single m 1] := by
      funext r; fin_cases r <;> simp [hψ0, hψ1, hψ2, hψ3]
    rw [hv, map_zero] at hc
    exact hc.symm
  rw [hpull]
  -- Evaluate ψ z a for any a ∈ Fin N
  have hcoord : ∀ a : Fin N,
      (∀ z, ψ z a = if a = i then z 0 else if a = j then z 1 else if a = k then z 2
        else if a = m then z 3 else 0) := by
    intro a z
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases h1 : a = i
    · subst h1; simp [hij, hik, him]
    · by_cases h2 : a = j
      · subst h2; simp [h1, hjk, hjm]
      · by_cases h3 : a = k
        · subst h3; simp [h1, h2, hkm]
        · by_cases h4 : a = m
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  -- Helper: if any of {p,q,s,t} is outside {i,j,k,m}, g = 0
  have hzero_out : ∀ a : Fin N, a ∉ ({i, j, k, m} : Finset (Fin N)) → ∀ z, ψ z a = 0 := by
    intro a ha z
    rw [hcoord a z]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
  -- Helper: deriv4Basis of z_a * z_b * z_c * z_d on Fin 4 (instantaneous algebraic proof!)
  have hfin4 : ∀ a b c d : Fin 4,
      deriv4Basis (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) 0 1 2 3 =
        if ({a, b, c, d} : Finset (Fin 4)) = Finset.univ then 1 else 0 := by
    intro a b c d
    by_cases huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ
    · simp only [huniv, ↓reduceIte]
      have h0 : (0 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have h1 : (1 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have h2 : (2 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have h3 : (3 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have heq : (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) =
          fun z => z 0 * z 1 * z 2 * z 3 := by
        funext z
        have hzero_iff : ∀ u : Fin 4, z u = 0 → z a * z b * z c * z d = 0 := fun u hu => by
          have hum : u ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hum
          rcases hum with rfl | rfl | rfl | rfl <;> simp [hu]
        rcases zmod2_eq_zero_or_one (z 0) with hz0 | hz0
        · rw [hzero_iff 0 hz0, hz0]; simp
        · rcases zmod2_eq_zero_or_one (z 1) with hz1 | hz1
          · rw [hzero_iff 1 hz1, hz1]; simp
          · rcases zmod2_eq_zero_or_one (z 2) with hz2 | hz2
            · rw [hzero_iff 2 hz2, hz2]; simp
            · rcases zmod2_eq_zero_or_one (z 3) with hz3 | hz3
              · rw [hzero_iff 3 hz3, hz3]; simp
              · have hall1 : ∀ u : Fin 4, z u = 1 := fun u => by
                  fin_cases u <;> assumption
                simp [hall1]
      rw [heq]
      decide
    · simp only [huniv, ↓reduceIte]
      have hex_miss : ∃ r : Fin 4, r ∉ ({a, b, c, d} : Finset (Fin 4)) := by
        by_contra h
        push Not at h
        apply huniv
        ext r; simp [h r]
      rcases hex_miss with ⟨r, hr⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hderiv_r : f2Deriv (Pi.single r (1 : ZMod 2))
          (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 := by
        funext z
        simp only [f2Deriv, Pi.add_apply, Pi.zero_apply,
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.1),
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.2.1),
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.2.2.1),
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.2.2.2),
          add_zero, zmod2_add_self]
      let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
      let e1 : Fin 4 → ZMod 2 := Pi.single 1 1
      let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
      let e3 : Fin 4 → ZMod 2 := Pi.single 3 1
      unfold deriv4Basis
      change f2Deriv e0 (f2Deriv e1 (f2Deriv e2 (f2Deriv e3
          (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d)))) 0 = 0
      fin_cases r
      · change f2Deriv e0 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [f2Deriv_comm e0 e1, f2Deriv_comm e0 e2, f2Deriv_comm e0 e3,
            hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
      · change f2Deriv e1 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [f2Deriv_comm e1 e2, f2Deriv_comm e1 e3,
            hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
      · change f2Deriv e2 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [f2Deriv_comm e2 e3,
            hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
      · change f2Deriv e3 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
  by_cases hsub : ({p, q, s, t} : Finset (Fin N)) = {i, j, k, m}
  · simp only [hsub, ↓reduceIte]
    -- Each of p, q, s, t lies in {i, j, k, m}; map to Fin 4
    let idxOf : Fin N → Fin 4 := fun a =>
      if a = i then 0 else if a = j then 1 else if a = k then 2 else 3
    have hmem_all : ∀ a ∈ ({p, q, s, t} : Finset (Fin N)),
        a = i ∨ a = j ∨ a = k ∨ a = m := by
      intro a ha
      rw [hsub] at ha
      simpa using ha
    have hψ_idx : ∀ a ∈ ({p, q, s, t} : Finset (Fin N)), ∀ z, ψ z a = z (idxOf a) := by
      intro a ha z
      rw [hcoord a z]
      rcases hmem_all a ha with rfl | rfl | rfl | rfl
      · simp [idxOf]
      · simp [idxOf, hij.symm]
      · simp [idxOf, hik.symm, hjk.symm]
      · simp [idxOf, him.symm, hjm.symm, hkm.symm]
    have hg_eq : g = fun z => z (idxOf p) * z (idxOf q) * z (idxOf s) * z (idxOf t) := by
      funext z
      dsimp only [g]
      rw [hψ_idx p (by simp) z, hψ_idx q (by simp) z, hψ_idx s (by simp) z, hψ_idx t (by simp) z]
    rw [hg_eq, hfin4]
    have huniv : ({idxOf p, idxOf q, idxOf s, idxOf t} : Finset (Fin 4)) = Finset.univ := by
      have himg : ({p, q, s, t} : Finset (Fin N)).image idxOf = {idxOf p, idxOf q, idxOf s, idxOf t} := by
        simp [Finset.image_insert]
      rw [← himg, hsub]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      fin_cases x
      · exact ⟨i, Or.inl rfl, by simp [idxOf]⟩
      · exact ⟨j, Or.inr (Or.inl rfl), by simp [idxOf, hij.symm]⟩
      · exact ⟨k, Or.inr (Or.inr (Or.inl rfl)), by simp [idxOf, hik.symm, hjk.symm]⟩
      · exact ⟨m, Or.inr (Or.inr (Or.inr rfl)), by simp [idxOf, him.symm, hjm.symm, hkm.symm]⟩
    simp [huniv]
  · simp only [hsub, ↓reduceIte]
    -- Either some element of {p,q,s,t} is outside {i,j,k,m} (so g = 0),
    -- or all are inside {i,j,k,m} so {idxOf p, idxOf q, idxOf s, idxOf t} ≠ univ
    by_cases hall : p ∈ ({i, j, k, m} : Finset (Fin N)) ∧ q ∈ ({i, j, k, m} : Finset (Fin N)) ∧
        s ∈ ({i, j, k, m} : Finset (Fin N)) ∧ t ∈ ({i, j, k, m} : Finset (Fin N))
    · let idxOf : Fin N → Fin 4 := fun a =>
        if a = i then 0 else if a = j then 1 else if a = k then 2 else 3
      have hψ_idx : ∀ a ∈ ({i, j, k, m} : Finset (Fin N)), ∀ z, ψ z a = z (idxOf a) := by
        intro a ha z
        rw [hcoord a z]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · simp [idxOf]
        · simp [idxOf, hij.symm]
        · simp [idxOf, hik.symm, hjk.symm]
        · simp [idxOf, him.symm, hjm.symm, hkm.symm]
      have hg_eq : g = fun z => z (idxOf p) * z (idxOf q) * z (idxOf s) * z (idxOf t) := by
        funext z
        dsimp only [g]
        rw [hψ_idx p hall.1 z, hψ_idx q hall.2.1 z, hψ_idx s hall.2.2.1 z, hψ_idx t hall.2.2.2 z]
      rw [hg_eq, hfin4]
      have hne_univ : ({idxOf p, idxOf q, idxOf s, idxOf t} : Finset (Fin 4)) ≠ Finset.univ := by
        intro huniv
        apply hsub
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hall.1
          · exact hall.2.1
          · exact hall.2.2.1
          · exact hall.2.2.2
        · have hcard4 : ({i, j, k, m} : Finset (Fin N)).card = 4 := by
            simp [Finset.card_insert_of_notMem, hij, hik, him, hjk, hjm, hkm]
          have hcard_img : (({p, q, s, t} : Finset (Fin N)).image idxOf).card = 4 := by
            have himg : ({p, q, s, t} : Finset (Fin N)).image idxOf =
                {idxOf p, idxOf q, idxOf s, idxOf t} := by simp [Finset.image_insert]
            rw [himg, huniv]; decide
          have hle := Finset.card_image_le (s := ({p, q, s, t} : Finset (Fin N))) (f := idxOf)
          omega
      simp [hne_univ]
    · have hg0 : g = 0 := by
        funext z
        dsimp only [g]
        by_cases hp : p ∈ ({i, j, k, m} : Finset (Fin N))
        · by_cases hq : q ∈ ({i, j, k, m} : Finset (Fin N))
          · by_cases hs : s ∈ ({i, j, k, m} : Finset (Fin N))
            · have ht : t ∉ ({i, j, k, m} : Finset (Fin N)) := fun ht => hall ⟨hp, hq, hs, ht⟩
              rw [hzero_out t ht z]; simp
            · rw [hzero_out s hs z]; simp
          · rw [hzero_out q hq z]; simp
        · rw [hzero_out p hp z]; simp
      rw [hg0]
      exact deriv4Basis_eq_zero_of_isDegLe3 (isDegLe_const 3 0) 0 1 2 3

/-- Exterior wedge evaluation for `sympQuad N r hr * B` where `B = ∑_{s < t} b s t * y s * y t`:
1. Any non-paired `(s, t)` disjoint from some pair `{2p, 2p+1}` of `sympQuad` satisfies `b s t = 0`.
2. Any two pairs `{2p, 2p+1}` and `{2q, 2q+1}` (`p < q < r`) satisfy `b (2p) (2p+1) = b (2q) (2q+1)`. -/
lemma sympQuad_wedge_zero_extract {N r : ℕ} (hr : 2 * r ≤ N)
    (b : Fin N → Fin N → ZMod 2)
    (hdeg3 : IsDegLe 3 (fun y : Fin N → ZMod 2 =>
      sympQuad N r hr y *
        ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t)) :
    (∀ (p : Fin r) (s t : Fin N), s < t →
      s.1 ≠ 2 * p.1 → s.1 ≠ 2 * p.1 + 1 → t.1 ≠ 2 * p.1 → t.1 ≠ 2 * p.1 + 1 →
      (∀ q : Fin r, ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1)) → b s t = 0) ∧
    (∀ (p q : Fin r), p < q →
      b ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ =
      b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) := by
  let B : (Fin N → ZMod 2) → ZMod 2 := fun y =>
    ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t
  have hexpand : (fun y : Fin N → ZMod 2 => sympQuad N r hr y * B y) =
      fun y => ∑ p : Fin r, ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
        b s t * (y ⟨2 * p.1, by omega⟩ * y ⟨2 * p.1 + 1, by omega⟩ * y s * y t) := by
    funext y
    unfold sympQuad B
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hsum_zero : ∀ {i j k m : Fin N},
      i ≠ j → i ≠ k → i ≠ m → j ≠ k → j ≠ m → k ≠ m →
      ∑ p : Fin r, ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
        b s t * (if ({(⟨2 * p.1, by omega⟩ : Fin N), ⟨2 * p.1 + 1, by omega⟩, s, t} : Finset (Fin N)) =
            {i, j, k, m} then (1 : ZMod 2) else 0) = 0 := by
    intro i j k m hij hik him hjk hjm hkm
    have h0 := deriv4Basis_eq_zero_of_isDegLe3 hdeg3 i j k m
    rw [hexpand] at h0
    rw [deriv4Basis_sum] at h0
    simp_rw [deriv4Basis_sum, deriv4Basis_smul,
      deriv4Basis_monomial4 hij hik him hjk hjm hkm] at h0
    exact h0
  constructor
  · -- Part 1: non-paired (s, t) disjoint from pair p
    intro p s t hst hs0 hs1 ht0 ht1 hnotpair
    let i : Fin N := ⟨2 * p.1, by omega⟩
    let j : Fin N := ⟨2 * p.1 + 1, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i, j] at this
    have his : i ≠ s := fun h => hs0 (congrArg Fin.val h).symm
    have hit : i ≠ t := fun h => ht0 (congrArg Fin.val h).symm
    have hjs : j ≠ s := fun h => hs1 (congrArg Fin.val h).symm
    have hjt : j ≠ t := fun h => ht1 (congrArg Fin.val h).symm
    have hst' : s ≠ t := ne_of_lt hst
    have h0 := hsum_zero hij his hit hjs hjt hst'
    rw [Finset.sum_eq_single p] at h0
    · rw [Finset.sum_eq_single s] at h0
      · rw [Finset.sum_eq_single t] at h0
        · simpa [i, j] using h0
        · intro t' ht' ht't
          have hst'_lt : s < t' := (Finset.mem_filter.mp ht').2
          have hne : ({i, j, s, t'} : Finset (Fin N)) ≠ {i, j, s, t} := by
            intro heq
            have htmem : t ∈ ({i, j, s, t'} : Finset (Fin N)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
            rcases htmem with h | h | h | h
            · exact hit h.symm
            · exact hjt h.symm
            · exact hst' h.symm
            · exact ht't h.symm
          simp [i, j, hne]
        · intro ht_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hst⟩) ht_not
      · intro s' _ hs's
        refine Finset.sum_eq_zero fun t' ht' => ?_
        have hs't' : s' < t' := (Finset.mem_filter.mp ht').2
        have hne : ({i, j, s', t'} : Finset (Fin N)) ≠ {i, j, s, t} := by
          intro heq
          have hsmem : s ∈ ({i, j, s', t'} : Finset (Fin N)) := by rw [heq]; simp
          have htmem : t ∈ ({i, j, s', t'} : Finset (Fin N)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsmem htmem
          have h1 : s = s' ∨ s = t' := by
            rcases hsmem with h | h | h | h
            · exact absurd h.symm his
            · exact absurd h.symm hjs
            · exact Or.inl h
            · exact Or.inr h
          have h2 : t = s' ∨ t = t' := by
            rcases htmem with h | h | h | h
            · exact absurd h.symm hit
            · exact absurd h.symm hjt
            · exact Or.inl h
            · exact Or.inr h
          rcases h1 with rfl | rfl
          · exact hs's rfl
          · rcases h2 with rfl | rfl
            · exact absurd (lt_trans hst hs't') (lt_irrefl _)
            · exact hst' rfl
        simp [i, j, hne]
      · intro hs_not; exact absurd (Finset.mem_univ s) hs_not
    · intro p' _ hp'p
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun t' _ => ?_
      have hne : ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s', t'} : Finset (Fin N)) ≠
          {i, j, s, t} := by
        intro heq
        have hp'0 : (⟨2 * p'.1, by omega⟩ : Fin N) ∈ ({i, j, s, t} : Finset (Fin N)) := by
          rw [← heq]; simp
        have hp'1 : (⟨2 * p'.1 + 1, by omega⟩ : Fin N) ∈ ({i, j, s, t} : Finset (Fin N)) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'0 hp'1
        have hne_p : p'.1 ≠ p.1 := fun h => hp'p (Fin.ext h)
        have h0_st : (⟨2 * p'.1, by omega⟩ : Fin N) = s ∨ (⟨2 * p'.1, by omega⟩ : Fin N) = t := by
          rcases hp'0 with h | h | h | h
          · have := congrArg Fin.val h; simp [i] at this; omega
          · have := congrArg Fin.val h; simp [j] at this; omega
          · exact Or.inl h
          · exact Or.inr h
        have h1_st : (⟨2 * p'.1 + 1, by omega⟩ : Fin N) = s ∨ (⟨2 * p'.1 + 1, by omega⟩ : Fin N) = t := by
          rcases hp'1 with h | h | h | h
          · have := congrArg Fin.val h; simp [i] at this; omega
          · have := congrArg Fin.val h; simp [j] at this; omega
          · exact Or.inl h
          · exact Or.inr h
        rcases h0_st with h0s | h0t <;> rcases h1_st with h1s | h1t
        · have := congrArg Fin.val (h0s.trans h1s.symm); simp at this
        · exact hnotpair p' ⟨(congrArg Fin.val h0s).symm, (congrArg Fin.val h1t).symm⟩
        · have hs_val : s.1 = 2 * p'.1 + 1 := (congrArg Fin.val h1s).symm
          have ht_val : t.1 = 2 * p'.1 := (congrArg Fin.val h0t).symm
          have : s.1 < t.1 := hst
          omega
        · have := congrArg Fin.val (h0t.trans h1t.symm); simp at this
      simp [hne]
    · intro hp_not; exact absurd (Finset.mem_univ p) hp_not
  · -- Part 2: paired terms for p < q < r must be equal
    intro p q hpq
    let i : Fin N := ⟨2 * p.1, by omega⟩
    let j : Fin N := ⟨2 * p.1 + 1, by omega⟩
    let k : Fin N := ⟨2 * q.1, by omega⟩
    let m : Fin N := ⟨2 * q.1 + 1, by omega⟩
    have hpq_lt : p.1 < q.1 := hpq
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i, j] at this
    have hik : i ≠ k := fun h => by have := congrArg Fin.val h; simp [i, k] at this; omega
    have him : i ≠ m := fun h => by have := congrArg Fin.val h; simp [i, m] at this; omega
    have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; simp [j, k] at this; omega
    have hjm : j ≠ m := fun h => by have := congrArg Fin.val h; simp [j, m] at this; omega
    have hkm : k ≠ m := fun h => by have := congrArg Fin.val h; simp [k, m] at this
    have h0 := hsum_zero hij hik him hjk hjm hkm
    -- Only p' = p (with (s', t') = (k, m)) and p' = q (with (s', t') = (i, j)) survive!
    have hpair_eval : ∀ (u₁ u₂ u₃ u₄ : Fin N), u₁ < u₂ → u₃ < u₄ →
        u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ →
        (∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
          b s t * (if ({u₁, u₂, s, t} : Finset (Fin N)) = {u₁, u₂, u₃, u₄} then (1 : ZMod 2) else 0)) =
        b u₃ u₄ := by
      intro a' b' c' d' hab' hcd' hac' had' hbc' hbd'
      rw [Finset.sum_eq_single c']
      · rw [Finset.sum_eq_single d']
        · simp
        · intro t' ht' ht'd
          have hne : ({a', b', c', t'} : Finset (Fin N)) ≠ {a', b', c', d'} := by
            intro heq
            have hdmem : d' ∈ ({a', b', c', t'} : Finset (Fin N)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
            rcases hdmem with h | h | h | h
            · exact had' h.symm
            · exact hbd' h.symm
            · exact ne_of_lt hcd' h.symm
            · exact ht'd h.symm
          simp [hne]
        · intro hd_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d', hcd'⟩) hd_not
      · intro s' _ hs'c
        refine Finset.sum_eq_zero fun t' ht' => ?_
        have hs't' : s' < t' := (Finset.mem_filter.mp ht').2
        have hne : ({a', b', s', t'} : Finset (Fin N)) ≠ {a', b', c', d'} := by
          intro heq
          have hcmem : c' ∈ ({a', b', s', t'} : Finset (Fin N)) := by rw [heq]; simp
          have hdmem : d' ∈ ({a', b', s', t'} : Finset (Fin N)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcmem hdmem
          have h1 : c' = s' ∨ c' = t' := by
            rcases hcmem with h | h | h | h
            · exact absurd h.symm hac'
            · exact absurd h.symm hbc'
            · exact Or.inl h
            · exact Or.inr h
          have h2 : d' = s' ∨ d' = t' := by
            rcases hdmem with h | h | h | h
            · exact absurd h.symm had'
            · exact absurd h.symm hbd'
            · exact Or.inl h
            · exact Or.inr h
          rcases h1 with rfl | rfl
          · exact hs'c rfl
          · rcases h2 with rfl | rfl
            · exact absurd (lt_trans hcd' hs't') (lt_irrefl _)
            · exact ne_of_lt hcd' rfl
        simp [hne]
      · intro hc_not; exact absurd (Finset.mem_univ c') hc_not
    have hsplit_pq :
        ∑ p' : Fin r, ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
          b s t * (if ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s, t} : Finset (Fin N)) =
              {i, j, k, m} then (1 : ZMod 2) else 0) =
        b k m + b i j := by
      have hpq_ne : p ≠ q := ne_of_lt hpq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq_ne.symm, Finset.mem_univ q⟩)]
      have hrest :
          ∑ p' ∈ (Finset.univ.erase p).erase q, ∑ s : Fin N,
            ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
              b s t * (if ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s, t} : Finset (Fin N)) =
                  {i, j, k, m} then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p' hp' => Finset.sum_eq_zero fun s _ =>
          Finset.sum_eq_zero fun t _ => ?_
        have hp'q : p'.1 ≠ q.1 := fun h => (Finset.mem_erase.mp hp').1 (Fin.ext h)
        have hp'p : p'.1 ≠ p.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hp').2).1 (Fin.ext h)
        have hne : ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s, t} : Finset (Fin N)) ≠
            {i, j, k, m} := by
          intro heq
          have hmem : (⟨2 * p'.1, by omega⟩ : Fin N) ∈ ({i, j, k, m} : Finset (Fin N)) := by
            rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h <;>
            (have := congrArg Fin.val h; simp [i, j, k, m] at this; omega)
        simp [hne]
      rw [hrest, add_zero]
      have hij_lt : i < j := by change 2 * p.1 < 2 * p.1 + 1; omega
      have hkm_lt : k < m := by change 2 * q.1 < 2 * q.1 + 1; omega
      congr 1
      · exact hpair_eval i j k m hij_lt hkm_lt hik him hjk hjm
      · have heqset : ({i, j, k, m} : Finset (Fin N)) = {k, m, i, j} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simp_rw [heqset]
        exact hpair_eval k m i j hkm_lt hij_lt hik.symm hjk.symm him.symm hjm.symm
    rw [hsplit_pq] at h0
    calc b i j = (b k m + b i j) + b k m := by
          calc b i j = (b k m + b k m) + b i j := by rw [zmod2_add_self, zero_add]
            _ = _ := by ring
      _ = b k m := by rw [h0, zero_add]

/-! ### 3.4 Step A Core Lemma: Two Homogeneous Parity Cuts Kill Any Deg-3 Product of Quadratics -/

/-- **Step A Core Lemma (Two-Cut Cubic Erasure):**
If `u, v : (Fin N → 𝔽₂) → 𝔽₂` have `deg(u) ≤ 2`, `deg(v) ≤ 2`, and `deg(u * v) ≤ 3`,
then there exist TWO homogeneous linear functionals `λ₁, λ₂ : (Fin N → 𝔽₂) →ₗ 𝔽₂`
such that on `K = ker λ₁ ⊓ ker λ₂`, `deg((u * v)|_K) ≤ 2`. -/
theorem stepA_single_cubic_two_cuts {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsDegLe 2 u) (hv : IsDegLe 2 v) (huv : IsDegLe 3 (fun x => u x * v x)) :
    ∃ (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      IsDegLe 2 (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1) := by
  -- Put u into purely linear symplectic coordinates y = Φ⁻¹ x: u (Φ y) = sympQuad N r hr y + α y + c₁
  obtain ⟨r, hr, Φ, α, c₁, huΦ⟩ := symplectic_linear_basis N u hu
  let v' : (Fin N → ZMod 2) → ZMod 2 := fun y => v (Φ y)
  have hv' : IsDegLe 2 v' := isDegLe_comp_linear Φ.toLinearMap hv
  obtain ⟨β, c₂, hv'poly⟩ := isDegLe_two_eq_quad_add_affine hv'
  let b : Fin N → Fin N → ZMod 2 := polarMatrix v'
  let A : (Fin N → ZMod 2) → ZMod 2 := sympQuad N r hr
  let B : (Fin N → ZMod 2) → ZMod 2 := fun y =>
    ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t
  have hA_deg : IsDegLe 2 A := sympQuad_isDegLe_two hr
  have hB_deg : IsDegLe 2 B := by
    refine isDegLe_sum Finset.univ _ fun s _ => isDegLe_sum _ _ fun t _ => ?_
    have h : (fun y : Fin N → ZMod 2 => b s t * y s * y t) =
        fun y => b s t * (coordLin s y * coordLin t y) := by funext y; simp [coordLin, mul_assoc]
    rw [h]
    exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
  -- Helper: pull back two linear functionals from y-coords to x-coords via Φ⁻¹
  have finish_in_y : ∀ (μ₁ μ₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      IsDegLe 2 (fun y : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (Φ y.1) * v' y.1) →
      ∃ (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        IsDegLe 2 (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1) := by
    intro μ₁ μ₂ hK
    let L₁ := μ₁.comp Φ.symm.toLinearMap
    let L₂ := μ₂.comp Φ.symm.toLinearMap
    refine ⟨L₁, L₂, ?_⟩
    let mapK : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) →ₗ[ZMod 2]
        ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
      { toFun := fun x => ⟨Φ.symm x.1, x.2.1, x.2.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add Φ.symm _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul Φ.symm _ _) }
    have heq : (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1) =
        fun x => (fun y : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (Φ y.1) * v' y.1) (mapK x) := by
      funext x
      simp [mapK, v']
    rw [heq]
    exact isDegLe_comp_linear mapK
      (f := fun y : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (Φ y.1) * v' y.1) hK
  -- Extract IsDegLe 3 (A * B) from IsDegLe 3 (u (Φ ·) * v')
  have hAB_deg3 : IsDegLe 3 (fun y => A y * B y) := by
    have huv' : IsDegLe 3 (fun y => u (Φ y) * v' y) :=
      isDegLe_comp_linear Φ.toLinearMap (f := fun x => u x * v x) huv
    have hrest : IsDegLe 3 (fun y =>
        A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
        c₁ * B y + c₁ * β y + c₁ * c₂) := by
      have h1 : IsDegLe 3 (fun y => A y * β y) := isDegLe_mul hA_deg (isDegLe_linear 1 le_rfl β)
      have h2 : IsDegLe 3 (fun y => c₂ * A y) := isDegLe_mono (by omega) (isDegLe_smul c₂ hA_deg)
      have h3 : IsDegLe 3 (fun y => α y * B y) := isDegLe_mul (isDegLe_linear 1 le_rfl α) hB_deg
      have h4 : IsDegLe 3 (fun y => α y * β y) :=
        isDegLe_mono (by omega) (isDegLe_mul (isDegLe_linear 1 le_rfl α) (isDegLe_linear 1 le_rfl β))
      have h5 : IsDegLe 3 (fun y => c₂ * α y) := isDegLe_smul c₂ (isDegLe_linear 3 (by omega) α)
      have h6 : IsDegLe 3 (fun y => c₁ * B y) := isDegLe_mono (by omega) (isDegLe_smul c₁ hB_deg)
      have h7 : IsDegLe 3 (fun y => c₁ * β y) := isDegLe_smul c₁ (isDegLe_linear 3 (by omega) β)
      have h8 : IsDegLe 3 (fun _ : Fin N → ZMod 2 => c₁ * c₂) := isDegLe_const 3 _
      exact isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
        (isDegLe_add (isDegLe_add h1 h2) h3) h4) h5) h6) h7) h8
    have hAB_eq : (fun y => A y * B y) =
        (fun y => u (Φ y) * v' y) +
        (fun y => A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
          c₁ * B y + c₁ * β y + c₁ * c₂) := by
      funext y
      simp only [Pi.add_apply, huΦ y, hv'poly y]
      change A y * B y = (A y + α y + c₁) * (B y + β y + c₂) + _
      set R := A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
        c₁ * B y + c₁ * β y + c₁ * c₂
      have hexp : (A y + α y + c₁) * (B y + β y + c₂) = A y * B y + R := by dsimp only [R]; ring
      rw [hexp, add_assoc, zmod2_add_self, add_zero]
    rw [hAB_eq]
    exact isDegLe_add huv' hrest
  -- Case split on Dickson half-rank r: r = 0, r = 1, r = 2, r ≥ 3
  rcases r with _ | _ | _ | r'
  · -- Case r = 0: A = 0, cut α = 0 makes u constant c₁
    refine finish_in_y α 0 ?_
    have heq : (fun y : ↥(LinearMap.ker α ⊓ LinearMap.ker (0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =>
        u (Φ y.1) * v' y.1) = fun y => c₁ * v' y.1 := by
      funext y
      have hα0 : α y.1 = 0 := y.2.1
      rw [huΦ y.1]
      simp [sympQuad, hα0]
    rw [heq]
    exact isDegLe_smul c₁ (isDegLe_comp_linear (Submodule.subtype _) hv')
  · -- Case r = 1: A = y 0 * y 1, cuts y 0 = 0 and α = 0 make u constant c₁
    refine finish_in_y (coordLin ⟨0, by omega⟩) α ?_
    have heq : (fun y : ↥(LinearMap.ker (coordLin ⟨0, by omega⟩) ⊓ LinearMap.ker α) =>
        u (Φ y.1) * v' y.1) = fun y => c₁ * v' y.1 := by
      funext y
      have hy0 : y.1 ⟨0, by omega⟩ = 0 := y.2.1
      have hα0 : α y.1 = 0 := y.2.2
      rw [huΦ y.1]
      simp [sympQuad, hy0, hα0]
    rw [heq]
    exact isDegLe_smul c₁ (isDegLe_comp_linear (Submodule.subtype _) hv')
  · -- Case r = 2: A = y 0 * y 1 + y 2 * y 3
    have ⟨hnonpair, hpair⟩ := sympQuad_wedge_zero_extract hr b hAB_deg3
    -- All terms of B with t ≥ 4 vanish!
    have hout : ∀ s t : Fin N, s < t → 4 ≤ t.1 → b s t = 0 := by
      intro s t hst ht4
      -- Pick a pair p ∈ {0, 1} disjoint from {s, t} (t ≥ 4 is outside both pairs!)
      have hnotpair : ∀ q : Fin 2, ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1) := by
        intro q ⟨_, hq⟩; omega
      by_cases hs01 : s.1 = 0 ∨ s.1 = 1
      · exact hnonpair ⟨1, by omega⟩ s t hst (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) hnotpair
      · exact hnonpair ⟨0, by omega⟩ s t hst (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) hnotpair
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    let i3 : Fin N := ⟨3, by omega⟩
    have hb01_23 : b i0 i1 = b i2 i3 := hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
    -- Express B explicitly on {i0, i1, i2, i3}
    have hB_eq : ∀ y : Fin N → ZMod 2,
        B y = b i0 i1 * (y i0 * y i1 + y i2 * y i3) +
              b i0 i2 * (y i0 * y i2) + b i0 i3 * (y i0 * y i3) +
              b i1 i2 * (y i1 * y i2) + b i1 i3 * (y i1 * y i3) := by
      intro y
      have hsum_s : ∀ s : Fin N, 4 ≤ s.1 →
          ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t = 0 := by
        intro s hs
        refine Finset.sum_eq_zero fun t ht => ?_
        have hst : s < t := (Finset.mem_filter.mp ht).2
        rw [hout s t hst (by have : s.1 < t.1 := hst; omega)]; simp
      -- Restrict outer sum to {i0, i1, i2, i3}
      have hB_4 : B y =
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i0 < t), b i0 t * y i0 * y t) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i1 < t), b i1 t * y i1 * y t) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i2 < t), b i2 t * y i2 * y t) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i3 < t), b i3 t * y i3 * y t) := by
        unfold B
        let S4 : Finset (Fin N) := {i0, i1, i2, i3}
        have hsub_eq :
            ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t =
            ∑ s ∈ S4, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S4) fun s _ hs => ?_
          apply hsum_s s
          by_contra hlt4
          push Not at hlt4
          apply hs
          simp only [S4, Finset.mem_insert, Finset.mem_singleton]
          have : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        rw [hsub_eq]
        have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
        have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
        have h03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i0, i3] at this
        have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
        have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this
        have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
        simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
        ring
      -- Evaluate each of the 4 inner sums (only t < 4 contribute!)
      have eval_inner : ∀ (s : Fin N) (T : Finset (Fin N)),
          (∀ t : Fin N, s < t → t.1 < 4 → t ∈ T) →
          (∀ t ∈ T, s < t) →
          ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t =
            ∑ t ∈ T, b s t * y s * y t := by
        intro s T hcover hsubT
        symm
        refine Finset.sum_subset (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsubT t ht⟩) ?_
        intro t ht ht_not
        have hst : s < t := (Finset.mem_filter.mp ht).2
        have ht4 : 4 ≤ t.1 := by
          by_contra hlt4; push Not at hlt4
          exact ht_not (hcover t hst hlt4)
        rw [hout s t hst ht4]; simp
      have hS0 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i0 < t), b i0 t * y i0 * y t =
          b i0 i1 * y i0 * y i1 + b i0 i2 * y i0 * y i2 + b i0 i3 * y i0 * y i3 := by
        rw [eval_inner i0 {i1, i2, i3}
          (fun t ht hlt4 => by
            have : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by
              have : 0 < t.1 := ht; omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h)))
          (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> simp [i0, i1, i2, i3])]
        have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
        have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this
        have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
        ring
      have hS1 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i1 < t), b i1 t * y i1 * y t =
          b i1 i2 * y i1 * y i2 + b i1 i3 * y i1 * y i3 := by
        rw [eval_inner i1 {i2, i3}
          (fun t ht hlt4 => by
            have : t.1 = 2 ∨ t.1 = 3 := by have : 1 < t.1 := ht; omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h))
          (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp [i1, i2, i3])]
        have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
        simp only [Finset.sum_insert, Finset.mem_singleton, h23, not_false_eq_true,
          Finset.sum_singleton]
      have hS2 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i2 < t), b i2 t * y i2 * y t =
          b i2 i3 * y i2 * y i3 := by
        rw [eval_inner i2 {i3}
          (fun t ht hlt4 => by
            have : t.1 = 3 := by have : 2 < t.1 := ht; omega
            simp only [Finset.mem_singleton]
            exact Fin.ext this)
          (fun t ht => by
            simp only [Finset.mem_singleton] at ht
            subst ht; simp [i2, i3])]
        simp
      have hS3 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i3 < t), b i3 t * y i3 * y t = 0 := by
        rw [eval_inner i3 ∅
          (fun t ht hlt4 => by have : 3 < t.1 := ht; omega)
          (fun t ht => absurd ht (Finset.notMem_empty t))]
        simp
      rw [hB_4, hS0, hS1, hS2, hS3, ← hb01_23]
      ring
    -- EXACT POINTWISE IDENTITY: A y * B y = (ℓB y + cB) * A y !
    let ℓB : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (b i0 i2 + b i0 i3) • coordLin i0 +
      (b i1 i2 + b i1 i3) • coordLin i1 +
      (b i0 i2 + b i1 i2) • coordLin i2 +
      (b i0 i3 + b i1 i3) • coordLin i3
    let cB : ZMod 2 := b i0 i1 + b i0 i2 + b i0 i3 + b i1 i2 + b i1 i3
    have hA_eq : ∀ y : Fin N → ZMod 2, A y = y i0 * y i1 + y i2 * y i3 := fun y => by
      simp [A, sympQuad, Fin.sum_univ_two, i0, i1, i2, i3]
    have hAB_exact : ∀ y : Fin N → ZMod 2, A y * B y = (ℓB y + cB) * A y := by
      intro y
      rw [hA_eq y, hB_eq y]
      have h00 : y i0 * y i0 = y i0 := zmod2_mul_self _
      have h11 : y i1 * y i1 = y i1 := zmod2_mul_self _
      have h22 : y i2 * y i2 = y i2 := zmod2_mul_self _
      have h33 : y i3 * y i3 = y i3 := zmod2_mul_self _
      have hid02 : (y i0 * y i1 + y i2 * y i3) * (y i0 * y i2) =
          (y i0 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i0 * y i2)
            = (y i0 * y i0) * y i1 * y i2 + y i0 * (y i2 * y i2) * y i3 := by ring
          _ = y i0 * y i1 * y i2 + y i0 * y i2 * y i3 := by rw [h00, h22]
          _ = y i0 * y i1 * y i2 + y i0 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = (y i0 * y i0) * y i1 + y i0 * y i2 * y i3 + y i2 * y i0 * y i1 + (y i2 * y i2) * y i3 +
              y i0 * y i1 + y i2 * y i3 := by rw [h00, h22]; ring
          _ = (y i0 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hid03 : (y i0 * y i1 + y i2 * y i3) * (y i0 * y i3) =
          (y i0 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i0 * y i3)
            = (y i0 * y i0) * y i1 * y i3 + y i0 * y i2 * (y i3 * y i3) := by ring
          _ = y i0 * y i1 * y i3 + y i0 * y i2 * y i3 := by rw [h00, h33]
          _ = y i0 * y i1 * y i3 + y i0 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = (y i0 * y i0) * y i1 + y i0 * y i2 * y i3 + y i3 * y i0 * y i1 + y i2 * (y i3 * y i3) +
              y i0 * y i1 + y i2 * y i3 := by rw [h00, h33]; ring
          _ = (y i0 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hid12 : (y i0 * y i1 + y i2 * y i3) * (y i1 * y i2) =
          (y i1 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i1 * y i2)
            = y i0 * (y i1 * y i1) * y i2 + y i1 * (y i2 * y i2) * y i3 := by ring
          _ = y i0 * y i1 * y i2 + y i1 * y i2 * y i3 := by rw [h11, h22]
          _ = y i0 * y i1 * y i2 + y i1 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = y i0 * (y i1 * y i1) + y i1 * y i2 * y i3 + y i2 * y i0 * y i1 + (y i2 * y i2) * y i3 +
              y i0 * y i1 + y i2 * y i3 := by rw [h11, h22]; ring
          _ = (y i1 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hid13 : (y i0 * y i1 + y i2 * y i3) * (y i1 * y i3) =
          (y i1 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i1 * y i3)
            = y i0 * (y i1 * y i1) * y i3 + y i1 * y i2 * (y i3 * y i3) := by ring
          _ = y i0 * y i1 * y i3 + y i1 * y i2 * y i3 := by rw [h11, h33]
          _ = y i0 * y i1 * y i3 + y i1 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = y i0 * (y i1 * y i1) + y i1 * y i2 * y i3 + y i3 * y i0 * y i1 + y i2 * (y i3 * y i3) +
              y i0 * y i1 + y i2 * y i3 := by rw [h11, h33]; ring
          _ = (y i1 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hsq : (y i0 * y i1 + y i2 * y i3) * (y i0 * y i1 + y i2 * y i3) =
          y i0 * y i1 + y i2 * y i3 := zmod2_mul_self _
      set T := y i0 * y i1 + y i2 * y i3
      calc T * (b i0 i1 * T + b i0 i2 * (y i0 * y i2) + b i0 i3 * (y i0 * y i3) +
                b i1 i2 * (y i1 * y i2) + b i1 i3 * (y i1 * y i3))
          = b i0 i1 * (T * T) + b i0 i2 * (T * (y i0 * y i2)) + b i0 i3 * (T * (y i0 * y i3)) +
            b i1 i2 * (T * (y i1 * y i2)) + b i1 i3 * (T * (y i1 * y i3)) := by ring
        _ = b i0 i1 * T + b i0 i2 * ((y i0 + y i2 + 1) * T) + b i0 i3 * ((y i0 + y i3 + 1) * T) +
            b i1 i2 * ((y i1 + y i2 + 1) * T) + b i1 i3 * ((y i1 + y i3 + 1) * T) := by
              rw [hsq, hid02, hid03, hid12, hid13]
        _ = (ℓB y + cB) * T := by
            simp only [ℓB, cB, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              coordLin, LinearMap.coe_mk, AddHom.coe_mk]
            ring
    -- Two homogeneous cuts: μ₁ = α, μ₂ = β + ℓB!
    refine finish_in_y α (β + ℓB) ?_
    have heq : (fun y : ↥(LinearMap.ker α ⊓ LinearMap.ker (β + ℓB)) => u (Φ y.1) * v' y.1) =
        fun y => (cB + c₂) * A y.1 + c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by
      funext y
      have hα0 : α y.1 = 0 := y.2.1
      have hβℓ0 : β y.1 + ℓB y.1 = 0 := y.2.2
      rw [huΦ y.1, hv'poly y.1]
      change (A y.1 + α y.1 + c₁) * (B y.1 + β y.1 + c₂) = _
      rw [hα0, add_zero]
      calc (A y.1 + c₁) * (B y.1 + β y.1 + c₂)
          = A y.1 * B y.1 + β y.1 * A y.1 + c₂ * A y.1 + c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by ring
        _ = (ℓB y.1 + cB) * A y.1 + β y.1 * A y.1 + c₂ * A y.1 +
            c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by rw [hAB_exact y.1]
        _ = (β y.1 + ℓB y.1) * A y.1 + (cB + c₂) * A y.1 +
            c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by ring
        _ = (cB + c₂) * A y.1 + c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by rw [hβℓ0, zero_mul, zero_add]
    rw [heq]
    let inc := (LinearMap.ker α ⊓ LinearMap.ker (β + ℓB)).subtype
    exact isDegLe_add (isDegLe_add (isDegLe_add
      (isDegLe_smul (cB + c₂) (isDegLe_comp_linear inc hA_deg))
      (isDegLe_smul c₁ (isDegLe_comp_linear inc hB_deg)))
      (isDegLe_smul c₁ (isDegLe_comp_linear inc (isDegLe_linear 2 (by omega) β))))
      (isDegLe_const 2 _)
  · -- Case r = r' + 3 ≥ 3: B = 0 or B = A!
    have ⟨hnonpair, hpair⟩ := sympQuad_wedge_zero_extract hr b hAB_deg3
    -- Every non-paired (s, t) vanishes because there are ≥ 3 disjoint pairs in A!
    have hall_nonpair : ∀ s t : Fin N, s < t →
        (∀ q : Fin (r' + 3), ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1)) → b s t = 0 := by
      intro s t hst hnotpair
      -- Find p ∈ {0, 1, 2} whose pair {2p, 2p+1} avoids both s and t
      have hp_ex : ∃ p : Fin (r' + 3),
          s.1 ≠ 2 * p.1 ∧ s.1 ≠ 2 * p.1 + 1 ∧ t.1 ≠ 2 * p.1 ∧ t.1 ≠ 2 * p.1 + 1 := by
        by_cases h0 : s.1 ≠ 0 ∧ s.1 ≠ 1 ∧ t.1 ≠ 0 ∧ t.1 ≠ 1
        · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
        · by_cases h1 : s.1 ≠ 2 ∧ s.1 ≠ 3 ∧ t.1 ≠ 2 ∧ t.1 ≠ 3
          · exact ⟨⟨1, by omega⟩, by simpa using h1⟩
          · exact ⟨⟨2, by omega⟩, by simp; omega⟩
      rcases hp_ex with ⟨p, h1, h2, h3, h4⟩
      exact hnonpair p s t hst h1 h2 h3 h4 hnotpair
    let c0 : ZMod 2 := b ⟨0, by omega⟩ ⟨1, by omega⟩
    have hall_pair : ∀ q : Fin (r' + 3),
        b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = c0 := by
      intro q
      by_cases hq0 : q.1 = 0
      · have h1 : (⟨2 * q.1, by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext (by simp [hq0])
        have h2 : (⟨2 * q.1 + 1, by omega⟩ : Fin N) = ⟨1, by omega⟩ := Fin.ext (by simp [hq0])
        rw [h1, h2]
      · exact (hpair ⟨0, by omega⟩ q (by change 0 < q.1; omega)).symm
    -- Prove B y = c0 * A y for all y!
    have hB_eq : ∀ y : Fin N → ZMod 2, B y = c0 * A y := by
      intro y
      unfold B A sympQuad
      rw [Finset.mul_sum]
      -- Each pair q < r' + 3 gives s = 2q, t = 2q + 1
      let P_set : Finset (Fin N) := Finset.univ.image (fun q : Fin (r' + 3) => (⟨2 * q.1, by omega⟩ : Fin N))
      have houter :
          ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t =
          ∑ s ∈ P_set, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t := by
        symm
        refine Finset.sum_subset (Finset.subset_univ P_set) fun s _ hs => ?_
        refine Finset.sum_eq_zero fun t ht => ?_
        have hst : s < t := (Finset.mem_filter.mp ht).2
        have hnp : ∀ q : Fin (r' + 3), ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1) := by
          intro q ⟨hsq, _⟩
          apply hs
          exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, Fin.ext hsq.symm⟩
        rw [hall_nonpair s t hst hnp]; simp
      rw [houter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun q _ => ?_
        let s : Fin N := ⟨2 * q.1, by omega⟩
        let t0 : Fin N := ⟨2 * q.1 + 1, by omega⟩
        rw [Finset.sum_eq_single t0]
        · rw [hall_pair q]; ring
        · intro t ht htt0
          have hst : s < t := (Finset.mem_filter.mp ht).2
          have hnp : ∀ q' : Fin (r' + 3), ¬ (s.1 = 2 * q'.1 ∧ t.1 = 2 * q'.1 + 1) := by
            intro q' ⟨h1, h2⟩
            have hqq' : q.1 = q'.1 := by simp [s] at h1; omega
            apply htt0
            exact Fin.ext (by simp [t0, h2, hqq'])
          rw [hall_nonpair s t hst hnp]; simp
        · intro ht0_not
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t0, by change 2 * q.1 < 2 * q.1 + 1; omega⟩)
            ht0_not
      · intro q₁ _ q₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    rcases zmod2_eq_zero_or_one c0 with hc0 | hc0
    · -- B = 0: cut β = 0 makes v' constant c₂
      refine finish_in_y β 0 ?_
      have heq : (fun y : ↥(LinearMap.ker β ⊓ LinearMap.ker (0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =>
          u (Φ y.1) * v' y.1) = fun y => c₂ * u (Φ y.1) := by
        funext y
        have hβ0 : β y.1 = 0 := y.2.1
        rw [hv'poly y.1]
        change u (Φ y.1) * (B y.1 + β y.1 + c₂) = c₂ * u (Φ y.1)
        rw [hB_eq y.1, hc0, zero_mul, hβ0, zero_add, zero_add, mul_comm]
      rw [heq]
      exact isDegLe_smul c₂ (isDegLe_comp_linear (Φ.toLinearMap.comp (Submodule.subtype _)) hu)
    · -- B = A: cut α + β = 0 makes v' = u(Φ ·) + (c₁ + c₂), so uv = (1 + c₁ + c₂) * u(Φ ·)
      refine finish_in_y (α + β) 0 ?_
      have heq : (fun y : ↥(LinearMap.ker (α + β) ⊓ LinearMap.ker (0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =>
          u (Φ y.1) * v' y.1) = fun y => (1 + c₁ + c₂) * u (Φ y.1) := by
        funext y
        have hαβ : α y.1 + β y.1 = 0 := y.2.1
        have hβ_eq : β y.1 = α y.1 := by
          calc β y.1 = (α y.1 + β y.1) + α y.1 := by
                calc β y.1 = (α y.1 + α y.1) + β y.1 := by rw [zmod2_add_self, zero_add]
                  _ = _ := by ring
            _ = α y.1 := by rw [hαβ, zero_add]
        have hv_eq : v' y.1 = u (Φ y.1) + (c₁ + c₂) := by
          rw [hv'poly y.1, huΦ y.1]
          change B y.1 + β y.1 + c₂ = (A y.1 + α y.1 + c₁) + (c₁ + c₂)
          rw [hB_eq y.1, hc0, one_mul, hβ_eq]
          calc A y.1 + α y.1 + c₂
              = A y.1 + α y.1 + (c₁ + c₁) + c₂ := by rw [zmod2_add_self, add_zero]
            _ = _ := by ring
        rw [hv_eq]
        calc u (Φ y.1) * (u (Φ y.1) + (c₁ + c₂))
            = u (Φ y.1) * u (Φ y.1) + (c₁ + c₂) * u (Φ y.1) := by ring
          _ = u (Φ y.1) + (c₁ + c₂) * u (Φ y.1) := by rw [zmod2_mul_self]
          _ = (1 + c₁ + c₂) * u (Φ y.1) := by ring
      rw [heq]
      exact isDegLe_smul (1 + c₁ + c₂)
        (isDegLe_comp_linear (Φ.toLinearMap.comp (Submodule.subtype _)) hu)

/-! ### 3.5 General Quotient-Dimension Drop & Iterated Step A on Arbitrary-Depth Degree-3 Programs -/

/-- Dimension of the span of all wires of `P` restricted to a subspace `V`, modulo degree `≤ d`. -/
noncomputable def degQuotDimOn {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))

/-- Helper: every gate wire `N + g` of an `MCProgram` is the product of two affine combinations
of earlier wires `< N + g`. -/
lemma mcProgram_gate_wire_eq_mul {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (g : ℕ) (hg : g < m),
      ∃ (L₁ L₂ : MCAffine (N + g)),
        ∀ x : Fin N → ZMod 2,
          P.wireZ2 ⟨N + g, by omega⟩ x =
            (boolToZ2 L₁.const +
              ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
            (boolToZ2 L₂.const +
              ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
  | 0, .empty, _, hg => absurd hg (Nat.not_lt_zero _)
  | m' + 1, .gate prev line, g, hg => by
      by_cases hgm : g = m'
      · subst hgm
        refine ⟨line.lhs, line.rhs, fun x => ?_⟩
        have hlast : (⟨N + g, by omega⟩ : Fin (N + (g + 1))) = Fin.last (N + g) :=
          Fin.ext (by simp)
        have h1 : (MCProgram.gate prev line).wireZ2 (Fin.last (N + g)) x =
            line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (x j))) *
            line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (x j))) := by
          unfold MCProgram.wireZ2
          change boolToZ2 (Fin.snoc (α := fun _ => Bool)
            (prev.allWires (fun j => z2ToBool (x j)))
            (line.lhs.eval (prev.allWires (fun j => z2ToBool (x j))) &&
              line.rhs.eval (prev.allWires (fun j => z2ToBool (x j))))
            (Fin.last (N + g))) = _
          rw [Fin.snoc_last, boolToZ2_and]
          simp only [MCAffine.eval, boolToZ2_z2ToBool]
        rw [hlast, h1]
        simp only [MCAffine.evalZ2]
        have hprev_wire : ∀ j : Fin (N + g),
            boolToZ2 (prev.allWires (fun r => z2ToBool (x r)) j) =
            (MCProgram.gate prev line).wireZ2 ⟨j.1, by omega⟩ x := fun j => by
          have hcast : (⟨j.1, by omega⟩ : Fin (N + (g + 1))) = j.castSucc := Fin.ext rfl
          simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
        simp_rw [hprev_wire]
      · have hlt : g < m' := by omega
        rcases mcProgram_gate_wire_eq_mul prev g hlt with ⟨L₁, L₂, hprev⟩
        refine ⟨L₁, L₂, fun x => ?_⟩
        have h1 : (MCProgram.gate prev line).wireZ2 ⟨N + g, by omega⟩ x =
            prev.wireZ2 ⟨N + g, by omega⟩ x := by
          have hcast : (⟨N + g, by omega⟩ : Fin (N + (m' + 1))) =
              Fin.castSucc (⟨N + g, by omega⟩ : Fin (N + m')) := Fin.ext rfl
          simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
        rw [h1, hprev x]
        congr 1 <;>
          (congr 1; refine Finset.sum_congr rfl fun j _ => ?_;
           have h2 : (MCProgram.gate prev line).wireZ2 ⟨j.1, by omega⟩ x =
               prev.wireZ2 ⟨j.1, by omega⟩ x := by
             have hcast : (⟨j.1, by omega⟩ : Fin (N + (m' + 1))) =
                 Fin.castSucc (⟨j.1, by omega⟩ : Fin (N + m')) := Fin.ext rfl
             simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
           rw [h2])

/-- Helper: every input wire `r < N` of an `MCProgram` is simply the coordinate projection `x r`. -/
lemma mcProgram_input_wire_eq {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (r : Fin N) (x : Fin N → ZMod 2),
      P.wireZ2 ⟨r.1, by omega⟩ x = x r
  | 0, .empty, r, x => by
      simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool]
  | m' + 1, .gate prev line, r, x => by
      have hcast : (⟨r.1, by omega⟩ : Fin (N + (m' + 1))) =
          Fin.castSucc (⟨r.1, by omega⟩ : Fin (N + m')) := Fin.ext rfl
      have hstep : (MCProgram.gate prev line).wireZ2 ⟨r.1, by omega⟩ x =
          prev.wireZ2 ⟨r.1, by omega⟩ x := by
        simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
      rw [hstep]
      exact mcProgram_input_wire_eq prev r x

/-- Monotonicity of `degQuotDimOn` under subspace restriction, with a strict drop (`+ 1 ≤`)
whenever some wire that was NOT degree `≤ d` on `V` becomes degree `≤ d` on `V₁ ≤ V`! -/
lemma degQuotDimOn_le_of_le {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V) :
    degQuotDimOn P d V₁ ≤ degQuotDimOn P d V := by
  let inc : V₁ →ₗ[ZMod 2] V := Submodule.inclusion hle
  let pull : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun f x => f (inc x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_deg : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap pull := fun f hf =>
    isDegLe_comp_linear inc hf
  let Qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) pull hpull_deg
  let SV := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let SV₁ := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  have hmap : SV.map Qmap = SV₁ := by
    rw [Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  change Module.finrank (ZMod 2) SV₁ ≤ Module.finrank (ZMod 2) SV
  rw [← hmap]
  exact Submodule.finrank_map_le Qmap SV

lemma degQuotDimOn_strict_drop {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (i₀ : Fin (N + m))
    (hnot : ¬ IsDegLe d (fun x : V => P.wireZ2 i₀ x.1))
    (hyes : IsDegLe d (fun x : V₁ => P.wireZ2 i₀ x.1)) :
    degQuotDimOn P d V₁ + 1 ≤ degQuotDimOn P d V := by
  let inc : V₁ →ₗ[ZMod 2] V := Submodule.inclusion hle
  let pull : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun f x => f (inc x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_deg : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap pull := fun f hf =>
    isDegLe_comp_linear inc hf
  let Qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) pull hpull_deg
  let SV := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let SV₁ := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  let R : SV →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) := Qmap.domRestrict SV
  have hrange : LinearMap.range R = SV₁ := by
    have h1 : LinearMap.range R = SV.map Qmap := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, R, LinearMap.domRestrict_apply]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    rw [h1, Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  -- Witness nonzero element in ker R
  let q₀ : SV := ⟨Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i₀ x.1),
    Submodule.subset_span ⟨i₀, rfl⟩⟩
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i₀ x.1) = 0 :=
      congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hq₀_ker : q₀ ∈ LinearMap.ker R := by
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i₀ x.1) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker R) := by
    have hbot : LinearMap.ker R ≠ ⊥ := fun h => hq₀_ne (by rwa [h, Submodule.mem_bot] at hq₀_ker)
    have hne0 : Module.finrank (ZMod 2) (LinearMap.ker R) ≠ 0 := by
      intro h0
      exact hbot (Submodule.finrank_eq_zero.mp h0)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  rw [hrange] at hrn
  change Module.finrank (ZMod 2) SV₁ + 1 ≤ Module.finrank (ZMod 2) SV
  omega

lemma degQuotDimOn_top {N m : ℕ} (P : MCProgram N m) (d : ℕ) :
    degQuotDimOn P d (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) = degQuotDim P d := by
  let e : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) ≃ₗ[ZMod 2] (Fin N → ZMod 2) := Submodule.topEquiv
  let pullE : ((Fin N → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2]
      ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) :=
    { toFun := fun f x => f (e x)
      invFun := fun g x => g (e.symm x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext x; simp
      right_inv := fun g => by funext x; simp }
  have hdeg_map : (degLeSubmodule (Fin N → ZMod 2) d).map pullE.toLinearMap =
      degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d := by
    ext g
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact isDegLe_comp_linear e.toLinearMap hf
    · intro hg
      refine ⟨pullE.symm g, isDegLe_comp_linear e.symm.toLinearMap hg, pullE.apply_symm_apply g⟩
  let Qe : (((Fin N → ZMod 2) → ZMod 2) ⧸ degLeSubmodule (Fin N → ZMod 2) d) ≃ₗ[ZMod 2]
      (((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) ⧸
        degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d) :=
    Submodule.Quotient.equiv (degLeSubmodule (Fin N → ZMod 2) d)
      (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d) pullE hdeg_map
  have hspan_map :
      (Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule (Fin N → ZMod 2) d) (P.wireZ2 i))).map
        Qe.toLinearMap =
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d)
            (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1)) := by
    rw [Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  unfold degQuotDimOn degQuotDim
  rw [← hspan_map]
  exact LinearEquiv.finrank_map_eq Qe _

/-- **Iterated Step A (Arbitrary-Depth Degree-3 Cubic Erasure Theorem):**
For ANY `m`-AND arbitrary-depth program `P : MCProgram N m` with `IsDegLeProgram 3 P`,
there exists a linear subspace `V ≤ 𝔽₂^N` of codimension `N - finrank V ≤ 2 * cubicSpanDim P`
on which **EVERY wire of `P` simultaneously has semantic Boolean degree `≤ 2`**! -/
theorem stepA_deg3_program_erasure {N m : ℕ} (P : MCProgram N m)
    (hdeg : IsDegLeProgram 3 P) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      N - Module.finrank (ZMod 2) V ≤ 2 * cubicSpanDim P ∧
      ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1) := by
  classical
  -- Prove by induction on t for all subspaces V₀ with degQuotDimOn P 2 V₀ ≤ t
  have hgen : ∀ (t : ℕ) (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V₀ ≤ t →
      ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
        V ≤ V₀ ∧
        Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V ≤ 2 * t ∧
        ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1) := by
    intro t
    induction t with
    | zero =>
        intro V₀ ht0
        refine ⟨V₀, le_rfl, by omega, fun i => ?_⟩
        have hbot : Submodule.span (ZMod 2)
            (Set.range fun j : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V₀ 2) (fun x : V₀ => P.wireZ2 j x.1)) = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht0)
        have hmem : Submodule.Quotient.mk (p := degLeSubmodule V₀ 2)
            (fun x : V₀ => P.wireZ2 i x.1) ∈ (⊥ : Submodule (ZMod 2) _) := by
          rw [← hbot]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
        exact hmem
    | succ t ih =>
        intro V₀ ht
        by_cases hall : ∀ i : Fin (N + m), IsDegLe 2 (fun x : V₀ => P.wireZ2 i x.1)
        · exact ⟨V₀, le_rfl, by omega, hall⟩
        · -- Find the FIRST wire i₀ not of degree ≤ 2 on V₀
          have hex : ∃ k : ℕ, ∃ hk : k < N + m,
              ¬ IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨k, hk⟩ x.1) := by
            push Not at hall
            rcases hall with ⟨i, hi⟩
            exact ⟨i.1, i.isLt, hi⟩
          let k₀ := Nat.find hex
          have hk₀_spec : ∃ hk : k₀ < N + m, ¬ IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨k₀, hk⟩ x.1) :=
            Nat.find_spec hex
          rcases hk₀_spec with ⟨hk₀_lt, hk₀_not⟩
          have hk₀_min : ∀ k < k₀, ∀ hk : k < N + m,
              IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨k, hk⟩ x.1) := by
            intro k hlt hk
            by_contra hnot
            exact Nat.find_min hex hlt ⟨hk, hnot⟩
          -- k₀ cannot be an input wire (< N) because input wires are linear
          have hk₀_ge : N ≤ k₀ := by
            by_contra hltN
            push Not at hltN
            apply hk₀_not
            have heq : (fun x : V₀ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                (coordLin ⟨k₀, hltN⟩).comp V₀.subtype := by
              funext x
              exact mcProgram_input_wire_eq P ⟨k₀, hltN⟩ x.1
            rw [heq]
            exact isDegLe_linear 2 (by omega) _
          let g := k₀ - N
          have hg_lt : g < m := by omega
          have hNg : N + g = k₀ := by omega
          rcases mcProgram_gate_wire_eq_mul P g hg_lt with ⟨L₁, L₂, hgate⟩
          let u : V₀ → ZMod 2 := fun x =>
            boolToZ2 L₁.const +
              ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
          let v : V₀ → ZMod 2 := fun x =>
            boolToZ2 L₂.const +
              ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
          have hu_deg2 : IsDegLe 2 u :=
            isDegLe_add (isDegLe_const 2 _)
              (isDegLe_sum Finset.univ _ fun j _ =>
                isDegLe_smul _ (hk₀_min j.1 (by omega) (by omega)))
          have hv_deg2 : IsDegLe 2 v :=
            isDegLe_add (isDegLe_const 2 _)
              (isDegLe_sum Finset.univ _ fun j _ =>
                isDegLe_smul _ (hk₀_min j.1 (by omega) (by omega)))
          have huv_eq : (fun x : V₀ => u x * v x) = fun x : V₀ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1 := by
            funext x
            have hidx : (⟨N + g, by omega⟩ : Fin (N + m)) = ⟨k₀, hk₀_lt⟩ := Fin.ext hNg
            rw [← hidx, hgate x.1]
          have huv_deg3 : IsDegLe 3 (fun x : V₀ => u x * v x) := by
            rw [huv_eq]
            exact isDegLe_comp_linear V₀.subtype (hdeg ⟨k₀, hk₀_lt⟩)
          -- Transport u, v to Fin d → 𝔽₂ via basis of V₀ and apply Step A Core Lemma
          let d := Module.finrank (ZMod 2) V₀
          let eV₀ : V₀ ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V₀).equivFun
          obtain ⟨μ₁, μ₂, hcut⟩ := stepA_single_cubic_two_cuts
            (u := fun z => u (eV₀.symm z)) (v := fun z => v (eV₀.symm z))
            (isDegLe_comp_linear eV₀.symm.toLinearMap (f := u) hu_deg2)
            (isDegLe_comp_linear eV₀.symm.toLinearMap (f := v) hv_deg2)
            (isDegLe_comp_linear eV₀.symm.toLinearMap (f := fun x : V₀ => u x * v x) huv_deg3)
          let L₁' : V₀ →ₗ[ZMod 2] ZMod 2 := μ₁.comp eV₀.toLinearMap
          let L₂' : V₀ →ₗ[ZMod 2] ZMod 2 := μ₂.comp eV₀.toLinearMap
          let K : Submodule (ZMod 2) V₀ := LinearMap.ker L₁' ⊓ LinearMap.ker L₂'
          let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := K.map V₀.subtype
          have hV₁_le : V₁ ≤ V₀ := Submodule.map_subtype_le V₀ K
          -- Bound codimension drop: finrank V₀ - finrank V₁ ≤ 2
          have hcodim : Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V₁ ≤ 2 := by
            let π₂ : V₀ →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
              { toFun := fun x i => if i = 0 then L₁' x else L₂' x
                map_add' := fun _ _ => by
                  funext i; simp only [Pi.add_apply]; split_ifs <;> simp
                map_smul' := fun _ _ => by
                  funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
            have hker : LinearMap.ker π₂ = K := by
              ext x
              simp only [LinearMap.mem_ker, K, Submodule.mem_inf]
              constructor
              · intro hx
                exact ⟨by simpa [π₂] using congrFun hx 0, by simpa [π₂] using congrFun hx 1⟩
              · rintro ⟨h1, h2⟩
                funext i; fin_cases i <;> simp [π₂, h1, h2]
            have hrn := LinearMap.finrank_range_add_finrank_ker π₂
            have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
              have hle := Submodule.finrank_le (LinearMap.range π₂)
              simpa [Module.finrank_fin_fun] using hle
            have hV₁_dim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) K :=
              Submodule.finrank_map_subtype_eq V₀ K
            rw [hker] at hrn
            omega
          -- Wire ⟨k₀, hk₀_lt⟩ becomes IsDegLe 2 on V₁!
          have hk₀_yes : IsDegLe 2 (fun x : V₁ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) := by
            let toK : V₁ →ₗ[ZMod 2] ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
              { toFun := fun x =>
                  let hx : ⟨x.1, hV₁_le x.2⟩ ∈ K := by
                    rcases x.2 with ⟨y, hy, hyx⟩
                    have : y = ⟨x.1, hV₁_le x.2⟩ := Subtype.ext hyx
                    rwa [← this]
                  ⟨eV₀ ⟨x.1, hV₁_le x.2⟩, hx.1, hx.2⟩
                map_add' := fun x₁ x₂ => Subtype.ext (by
                  change eV₀ (Submodule.inclusion hV₁_le (x₁ + x₂)) =
                    eV₀ (Submodule.inclusion hV₁_le x₁) + eV₀ (Submodule.inclusion hV₁_le x₂)
                  rw [map_add, map_add])
                map_smul' := fun c x => Subtype.ext (by
                  change eV₀ (Submodule.inclusion hV₁_le (c • x)) =
                    c • eV₀ (Submodule.inclusion hV₁_le x)
                  rw [map_smul, map_smul]) }
            have heq : (fun x : V₁ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                fun x => (fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) =>
                  u (eV₀.symm z.1) * v (eV₀.symm z.1)) (toK x) := by
              funext x
              have h1 := congrFun huv_eq ⟨x.1, hV₁_le x.2⟩
              dsimp only [toK, LinearMap.coe_mk, AddHom.coe_mk]
              rw [LinearEquiv.symm_apply_apply]
              exact h1.symm
            rw [heq]
            exact isDegLe_comp_linear toK
              (f := fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (eV₀.symm z.1) * v (eV₀.symm z.1))
              hcut
          -- Dimension strictly drops by ≥ 1!
          have hdrop := degQuotDimOn_strict_drop P 2 hV₁_le ⟨k₀, hk₀_lt⟩ hk₀_not hk₀_yes
          obtain ⟨V₂, hV₂_le, hV₂_codim, hV₂_deg⟩ := ih V₁ (by omega)
          refine ⟨V₂, le_trans hV₂_le hV₁_le, ?_, hV₂_deg⟩
          have hdim_le1 : Module.finrank (ZMod 2) V₁ ≤ Module.finrank (ZMod 2) V₀ :=
            Submodule.finrank_mono hV₁_le
          have hdim_le2 : Module.finrank (ZMod 2) V₂ ≤ Module.finrank (ZMod 2) V₁ :=
            Submodule.finrank_mono hV₂_le
          omega
  obtain ⟨V, _, hcodim, hdeg2⟩ := hgen (cubicSpanDim P) ⊤ (by rw [degQuotDimOn_top])
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) = N := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [htop] at hcodim
  exact ⟨V, hcodim, hdeg2⟩


/-- Any rank-`≥ 4` quadratic `sympQuad N r hr y + α y + c` (`r ≥ 2`) has Hamming weight
strictly greater than `2^N / 4` (in fact `≥ 6 * 2^(N - 4) = (3/8) * 2^N`). -/
lemma sympQuad_weight_gt_quarter {N r : ℕ} (hr : 2 * r ≤ N) (hr2 : 2 ≤ r)
    (α : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    2 ^ N < 4 * (Finset.univ.filter fun y : Fin N → ZMod 2 =>
      sympQuad N r hr y + α y + c = 1).card := by
  have hN4 : 4 ≤ N := by omega
  -- 4-bit slice bound: for ALL (a₀, a₁, a₂, a₃, c'), wt(z₀z₁ + z₂z₃ + a·z + c') ≥ 6!
  have hslice4 : ∀ (a0 a1 a2 a3 c' : ZMod 2),
      6 ≤ (Finset.univ.filter fun z : Fin 4 → ZMod 2 =>
        z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + c' = 1).card := by
    decide
  -- Decompose Fin N → ZMod 2 ≃ (Fin 4 → ZMod 2) × (Fin (N - 4) → ZMod 2)
  let splitEquiv : (Fin N → ZMod 2) ≃ (Fin 4 → ZMod 2) × (Fin (N - 4) → ZMod 2) :=
    { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, fun j => y ⟨j.1 + 4, by omega⟩)
      invFun := fun p k =>
        if hk : k.1 < 4 then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - 4, by omega⟩
      left_inv := fun y => by
        funext k
        by_cases hk : k.1 < 4
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          exact congrArg y (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨z, w⟩ => by
        apply Prod.ext
        · funext i; simp [i.isLt]
        · funext j
          have hj : ¬ j.1 + 4 < 4 := by omega
          simp only [hj, ↓reduceDIte]
          exact congrArg w (Fin.ext (Nat.add_sub_cancel j.1 4)) }
  let a0 : ZMod 2 := α (Pi.single ⟨0, by omega⟩ 1)
  let a1 : ZMod 2 := α (Pi.single ⟨1, by omega⟩ 1)
  let a2 : ZMod 2 := α (Pi.single ⟨2, by omega⟩ 1)
  let a3 : ZMod 2 := α (Pi.single ⟨3, by omega⟩ 1)
  -- For each tail w, express q (splitEquiv.symm (z, w)) as z₀z₁ + z₂z₃ + a·z + c'(w)
  let cTail : (Fin (N - 4) → ZMod 2) → ZMod 2 := fun w =>
    (∑ k : Fin r, if hk : 2 ≤ k.1 then
      w ⟨2 * k.1 - 4, by omega⟩ * w ⟨2 * k.1 + 1 - 4, by omega⟩ else 0) +
    (∑ j : Fin (N - 4), α (Pi.single ⟨j.1 + 4, by omega⟩ 1) * w j) + c
  have hq_split : ∀ (z : Fin 4 → ZMod 2) (w : Fin (N - 4) → ZMod 2),
      sympQuad N r hr (splitEquiv.symm (z, w)) + α (splitEquiv.symm (z, w)) + c =
        z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + cTail w := by
    intro z w
    let y := splitEquiv.symm (z, w)
    have hy_lt : ∀ i : Fin 4, y ⟨i.1, by omega⟩ = z i := fun i => by
      simp [y, splitEquiv, i.isLt]
    have hy_ge : ∀ (k : Fin N) (_ : 4 ≤ k.1), y k = w ⟨k.1 - 4, by have := k.isLt; omega⟩ := fun k hk => by
      have hnot : ¬ k.1 < 4 := by omega
      simp [y, splitEquiv, hnot]
    -- Split sympQuad N r hr y into k = 0, k = 1, and k ≥ 2
    have hS : sympQuad N r hr y = z 0 * z 1 + z 2 * z 3 +
        ∑ k : Fin r, if hk : 2 ≤ k.1 then
          w ⟨2 * k.1 - 4, by omega⟩ * w ⟨2 * k.1 + 1 - 4, by omega⟩ else 0 := by
      unfold sympQuad
      let k0 : Fin r := ⟨0, by omega⟩
      let k1 : Fin r := ⟨1, by omega⟩
      have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
      have hrest :
          ∑ k : Fin r, (if hk : 2 ≤ k.1 then
            w ⟨2 * k.1 - 4, by omega⟩ * w ⟨2 * k.1 + 1 - 4, by omega⟩ else 0) =
          ∑ k ∈ (Finset.univ.erase k0).erase k1,
            y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
        have h0 : ¬ (2 ≤ k0.1) := by simp [k0]
        have h1 : ¬ (2 ≤ k1.1) := by simp [k1]
        simp only [h0, h1, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : k.1 ≠ 1 := fun hh => (Finset.mem_erase.mp hk).1 (Fin.ext hh)
        have hk0 : k.1 ≠ 0 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext hh)
        have hk2 : 2 ≤ k.1 := by omega
        simp only [hk2, ↓reduceDIte]
        rw [hy_ge ⟨2 * k.1, by omega⟩ (by simp; omega), hy_ge ⟨2 * k.1 + 1, by omega⟩ (by simp; omega)]
      have ht0 : y ⟨2 * k0.1, by omega⟩ * y ⟨2 * k0.1 + 1, by omega⟩ = z 0 * z 1 := by
        have := hy_lt 0; have := hy_lt 1; simp_all [k0]
      have ht1 : y ⟨2 * k1.1, by omega⟩ * y ⟨2 * k1.1 + 1, by omega⟩ = z 2 * z 3 := by
        have := hy_lt 2; have := hy_lt 3; simp_all [k1]
      rw [hrest, ht0, ht1, ← add_assoc]
    -- Split α y into indices 0..3 and indices ≥ 4
    have hα : α y = a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 +
        ∑ j : Fin (N - 4), α (Pi.single ⟨j.1 + 4, by omega⟩ 1) * w j := by
      conv_lhs => rw [pi_eq_sum_single y, map_sum]
      have hterm : ∀ k : Fin N, α (y k • Pi.single k 1) = α (Pi.single k 1) * y k := fun k => by
        rw [map_smul, smul_eq_mul, mul_comm]
      simp_rw [hterm]
      -- Partition Fin N into {0, 1, 2, 3} and {j + 4 | j : Fin (N - 4)}
      let S4 : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
      let Srest : Finset (Fin N) := Finset.univ.image (fun j : Fin (N - 4) => (⟨j.1 + 4, by omega⟩ : Fin N))
      have hunion : (Finset.univ : Finset (Fin N)) = S4 ∪ Srest := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, S4, Srest, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, true_and, true_iff]
        by_cases hk4 : k.1 < 4
        · left
          have : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        · right
          exact ⟨⟨k.1 - 4, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      have hdisj : Disjoint S4 Srest := by
        rw [Finset.disjoint_left]
        intro k hk4 hkr
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hk4
        simp only [Srest, Finset.mem_image, Finset.mem_univ, true_and] at hkr
        rcases hkr with ⟨j, rfl⟩
        rcases hk4 with h | h | h | h <;> (have := congrArg Fin.val h; simp at this)
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h03 : (⟨0, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h13 : (⟨1, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h23 : (⟨2, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
        have hy0 : y ⟨0, by omega⟩ = z 0 := hy_lt 0
        have hy1 : y ⟨1, by omega⟩ = z 1 := hy_lt 1
        have hy2 : y ⟨2, by omega⟩ = z 2 := hy_lt 2
        have hy3 : y ⟨3, by omega⟩ = z 3 := hy_lt 3
        rw [hy0, hy1, hy2, hy3]
        dsimp only [a0, a1, a2, a3]; ring
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hy_ge ⟨j.1 + 4, by omega⟩ (by simp)]
          congr 1
        · intro j₁ _ j₂ _ h
          exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    rw [hS, hα]
    dsimp only [cTail]; ring
  -- Count solutions via product decomposition
  have hcard_eq :
      (Finset.univ.filter fun y : Fin N → ZMod 2 => sympQuad N r hr y + α y + c = 1).card =
      ∑ w : Fin (N - 4) → ZMod 2,
        (Finset.univ.filter fun z : Fin 4 → ZMod 2 =>
          z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + cTail w = 1).card := by
    rw [Finset.card_filter, ← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hq_split z w]
  have hge : 6 * 2 ^ (N - 4) ≤
      (Finset.univ.filter fun y : Fin N → ZMod 2 => sympQuad N r hr y + α y + c = 1).card := by
    rw [hcard_eq]
    calc 6 * 2 ^ (N - 4)
        = (Fintype.card (Fin (N - 4) → ZMod 2)) * 6 := by simp [ZMod.card, mul_comm]
      _ = ∑ _w : Fin (N - 4) → ZMod 2, 6 := by simp
      _ ≤ ∑ w : Fin (N - 4) → ZMod 2,
            (Finset.univ.filter fun z : Fin 4 → ZMod 2 =>
              z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + cTail w = 1).card :=
          Finset.sum_le_sum fun w _ => hslice4 a0 a1 a2 a3 (cTail w)
  have hpow : 2 ^ N = 16 * 2 ^ (N - 4) := by
    calc 2 ^ N = 2 ^ (4 + (N - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (N - 4) := pow_add 2 4 (N - 4)
      _ = 16 * 2 ^ (N - 4) := by norm_num
  have hpos : 0 < 2 ^ (N - 4) := Nat.pow_pos (by norm_num)
  omega

/-- **Light-Fiber Quadratic Product Step:**
If `u, v, u * v : (Fin N → 𝔽₂) → 𝔽₂` all have degree `≤ 2`, then `polarForm (u * v)` equals
a linear combination of `polarForm u, polarForm v` PLUS a rank-`≤ 2` alternating form
`L₁ x * L₂ y + L₂ x * L₁ y`! -/
theorem deg2_product_polarForm_step {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsDegLe 2 u) (hv : IsDegLe 2 v) (hw : IsDegLe 2 (fun x => u x * v x)) :
    ∃ (cu cv : ZMod 2) (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x y : Fin N → ZMod 2,
        polarForm (fun z => u z * v z) x y =
          cu * polarForm u x y + cv * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
  -- The four fiber indicators f11 = uv, f10 = uv + u, f01 = uv + v, f00 = uv + u + v + 1
  -- partition 𝔽₂^N, so one of them has Hamming weight ≤ 2^N / 4!
  let f11 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x
  let f10 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x
  let f01 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + v x
  let f00 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x + v x + 1
  let wt : ((Fin N → ZMod 2) → ZMod 2) → ℕ := fun f =>
    (Finset.univ.filter fun x => f x = 1).card
  have hsum_wt : wt f11 + wt f10 + wt f01 + wt f00 = 2 ^ N := by
    have hcard : (Fintype.card (Fin N → ZMod 2)) = 2 ^ N := by simp [ZMod.card]
    rw [← hcard]
    simp only [wt, Finset.card_filter, ← Finset.sum_add_distrib]
    trans (∑ _x : Fin N → ZMod 2, 1)
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f11, f10, f01, f00]
      rcases zmod2_eq_zero_or_one (u x) with hu' | hu' <;>
      rcases zmod2_eq_zero_or_one (v x) with hv' | hv'
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']; decide
    · simp
  -- Any quadratic q with 4 * wt q ≤ 2^N has symplectic half-rank r ≤ 1!
  have hlight : ∀ q : (Fin N → ZMod 2) → ZMod 2, IsDegLe 2 q → 4 * wt q ≤ 2 ^ N →
      ∃ L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ∀ x y, polarForm q x y = L₁ x * L₂ y + L₂ x * L₁ y := by
    intro q hq hwt
    obtain ⟨r, hr, Φ, α, c, hqΦ⟩ := symplectic_linear_basis N q hq
    have hwt_Φ : wt q = (Finset.univ.filter fun y : Fin N → ZMod 2 =>
        sympQuad N r hr y + α y + c = 1).card := by
      unfold wt
      rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp Φ.toEquiv]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [hqΦ y]
    have hr_le1 : r ≤ 1 := by
      by_contra hge
      push Not at hge
      have hgt := sympQuad_weight_gt_quarter hr hge α c
      rw [← hwt_Φ] at hgt
      omega
    rcases r with _ | r'
    · refine ⟨0, 0, fun x y => ?_⟩
      have hcomp := polarForm_comp_linear Φ.toLinearMap q (Φ.symm x) (Φ.symm y)
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcomp
      rw [← hcomp]
      have hfn : (fun z => q (Φ z)) = (fun z => α z) + (fun _ => c) := by
        funext z; simp [hqΦ z, sympQuad]
      rw [hfn, polarForm_add_fn, polarForm_linear, polarForm_const]; simp
    · have hr'0 : r' = 0 := by omega
      subst hr'0
      let L₁ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨0, by omega⟩).comp Φ.symm.toLinearMap
      let L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨1, by omega⟩).comp Φ.symm.toLinearMap
      refine ⟨L₁, L₂, fun x y => ?_⟩
      have hcomp := polarForm_comp_linear Φ.toLinearMap q (Φ.symm x) (Φ.symm y)
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcomp
      rw [← hcomp]
      have hfn : (fun z => q (Φ z)) = (sympQuad N 1 hr + fun z => α z) + (fun _ => c) := funext hqΦ
      rw [hfn, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const,
          add_zero, add_zero, polarForm_sympQuad]
      simp [L₁, L₂, coordLin]
  -- Pick whichever of f11, f10, f01, f00 has 4 * wt ≤ 2^N
  have hfour : 4 * wt f11 ≤ 2 ^ N ∨ 4 * wt f10 ≤ 2 ^ N ∨ 4 * wt f01 ≤ 2 ^ N ∨ 4 * wt f00 ≤ 2 ^ N := by
    omega
  rcases hfour with h11 | h10 | h01 | h00
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f11 hw h11
    refine ⟨0, 0, L₁, L₂, fun x y => ?_⟩
    simpa [f11] using hpf x y
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f10 (isDegLe_add hw hu) h10
    refine ⟨1, 0, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    have hadd : polarForm f10 x y = polarForm (fun z => u z * v z) x y + polarForm u x y :=
      polarForm_add_fn (fun z => u z * v z) u x y
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + (polarForm (fun z => u z * v z) x y + polarForm u x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm u x y + polarForm u x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 0 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
            rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f01 (isDegLe_add hw hv) h01
    refine ⟨0, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    have hadd : polarForm f01 x y = polarForm (fun z => u z * v z) x y + polarForm v x y :=
      polarForm_add_fn (fun z => u z * v z) v x y
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm v x y + (polarForm (fun z => u z * v z) x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 0 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
            rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f00
      (isDegLe_add (isDegLe_add (isDegLe_add hw hu) hv) (isDegLe_const 2 1)) h00
    refine ⟨1, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    have hadd : polarForm f00 x y =
        polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y := by
      have hf00 : f00 = ((fun z => u z * v z) + u + v) + (fun _ => 1) := rfl
      rw [hf00, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn]
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + polarForm v x y +
            (polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y +
                  (polarForm u x y + polarForm u x y) + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
            rw [h]; ring

/-- Every wire of an `m`-AND arbitrary-depth `IsDegLeProgram 2` has its polar form in the
`𝔽₂`-span of `m` rank-`≤ 2` alternating bilinear forms `L₁ k x * L₂ k y + L₂ k x * L₁ k y`. -/
theorem deg2_program_polarForm_span {d : ℕ} :
    ∀ {m : ℕ} (P : MCProgram d m), IsDegLeProgram 2 P →
      ∃ (L₁ L₂ : Fin m → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
        ∀ w : Fin (d + m), ∃ c : Fin m → ZMod 2,
          ∀ x y : Fin d → ZMod 2,
            polarForm (P.wireZ2 w) x y =
              ∑ k : Fin m, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
  intro m P
  induction P with
  | empty =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun w => ⟨Fin.elim0, fun x y => ?_⟩⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hw : MCProgram.empty.wireZ2 w = coordLin w := by
        funext z; simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool, coordLin]
      rw [hw]; exact polarForm_linear (coordLin w) x y
  | @gate g prev line ih =>
      intro hdeg
      have hprev_eq : ∀ i : Fin (d + g),
          (MCProgram.gate prev line).wireZ2 i.castSucc = prev.wireZ2 i := fun i => by
        funext x; simp [MCProgram.wireZ2, MCProgram.allWires]
      have hdeg_prev : IsDegLeProgram 2 prev := fun i => by
        rw [← hprev_eq i]; exact hdeg i.castSucc
      obtain ⟨L₁, L₂, hspan⟩ := ih hdeg_prev
      let u : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      let v : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      have hlast_eq : (MCProgram.gate prev line).wireZ2 (Fin.last (d + g)) = fun z => u z * v z := by
        funext z
        unfold MCProgram.wireZ2
        change boolToZ2 (Fin.snoc (α := fun _ => Bool)
          (prev.allWires (fun j => z2ToBool (z j)))
          (line.lhs.eval (prev.allWires (fun j => z2ToBool (z j))) &&
            line.rhs.eval (prev.allWires (fun j => z2ToBool (z j)))) (Fin.last (d + g))) = _
        rw [Fin.snoc_last, boolToZ2_and]
        simp only [MCAffine.eval, boolToZ2_z2ToBool, u, v]
      have hu_deg : IsDegLe 2 u :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ =>
          isDegLe_smul _ (hdeg_prev i))
      have hv_deg : IsDegLe 2 v :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ =>
          isDegLe_smul _ (hdeg_prev i))
      have hw_deg : IsDegLe 2 (fun z => u z * v z) := by
        rw [← hlast_eq]; exact hdeg (Fin.last (d + g))
      have aff_in_span : ∀ A : MCAffine (d + g),
          ∃ c : Fin g → ZMod 2, ∀ x y : Fin d → ZMod 2,
            polarForm (fun z => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) x y =
              ∑ k : Fin g, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
        intro A
        choose coeff hcoeff using hspan
        refine ⟨fun k => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * coeff i k, fun x y => ?_⟩
        have hA : (fun z : Fin d → ZMod 2 => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) =
            (fun _ => boolToZ2 A.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * prev.wireZ2 i z) := rfl
        rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
        have hterm : ∀ i : Fin (d + g),
            polarForm (fun z => boolToZ2 (A.mask i) * prev.wireZ2 i z) x y =
            ∑ k : Fin g, (boolToZ2 (A.mask i) * coeff i k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
          intro i
          rw [polarForm_smul_fn, hcoeff i x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      obtain ⟨cu_vec, hcu⟩ := aff_in_span line.lhs
      obtain ⟨cv_vec, hcv⟩ := aff_in_span line.rhs
      obtain ⟨cu, cv, L₁new, L₂new, hstep⟩ := deg2_product_polarForm_step hu_deg hv_deg hw_deg
      refine ⟨Fin.snoc L₁ L₁new, Fin.snoc L₂ L₂new, fun w => ?_⟩
      refine Fin.lastCases ?_ ?_ w
      · refine ⟨Fin.snoc (fun k => cu * cu_vec k + cv * cv_vec k) 1, fun x y => ?_⟩
        change polarForm ((MCProgram.gate prev line).wireZ2 (Fin.last (d + g))) x y = _
        rw [hlast_eq, hstep x y, hcu x y, hcv x y, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro i
        obtain ⟨ci, hci⟩ := hspan i
        refine ⟨Fin.snoc ci 0, fun x y => ?_⟩
        rw [hprev_eq i, hci x y, Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]


/-- Pull back an affine form `a : MCAffine (N + g)` along a linear input substitution
`Φ : (Fin N' → 𝔽₂) →ₗ (Fin N → 𝔽₂)` (free XORs, preserving gate wires verbatim!). -/
def MCAffine.pullback {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) (a : MCAffine (N + g)) :
    MCAffine (N' + g) where
  const := a.const
  mask := fun idx =>
    if h : idx.1 < N' then
      z2ToBool (∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ (Pi.single ⟨idx.1, h⟩ 1) r)
    else
      a.mask (Fin.natAdd N ⟨idx.1 - N', by omega⟩)

/-- Pull back an `m`-AND `MCProgram N m` along a linear input map `Φ : 𝔽₂^{N'} →ₗ 𝔽₂^N`
using EXACTLY the same `m` AND gates. -/
def MCProgram.pullback {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ}, MCProgram N m → MCProgram N' m
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (prev.pullback Φ) ⟨line.lhs.pullback Φ, line.rhs.pullback Φ⟩

lemma mcAffine_pullback_evalZ2 {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (a : MCAffine (N + g)) (z : Fin N' → ZMod 2)
    (wOld : Fin (N + g) → Bool) (wNew : Fin (N' + g) → Bool)
    (hInOld : ∀ r : Fin N, boolToZ2 (wOld (Fin.castAdd g r)) = Φ z r)
    (hInNew : ∀ s : Fin N', boolToZ2 (wNew (Fin.castAdd g s)) = z s)
    (hGate : ∀ j : Fin g, wNew (Fin.natAdd N' j) = wOld (Fin.natAdd N j)) :
    (a.pullback Φ).evalZ2 wNew = a.evalZ2 wOld := by
  unfold MCAffine.evalZ2
  congr 1
  -- Split both sums into input part + gate part using Fin.sum_univ_add
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · -- Input part: ∑ s : Fin N', (∑ r : Fin N, mask_r * Φ e_s r) * z s = ∑ r : Fin N, mask_r * Φ z r
    have hterm_new : ∀ s : Fin N',
        boolToZ2 ((a.pullback Φ).mask (Fin.castAdd g s)) * boolToZ2 (wNew (Fin.castAdd g s)) =
        (∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ (Pi.single s 1) r) * z s := by
      intro s
      rw [hInNew s]
      simp only [MCAffine.pullback, Fin.val_castAdd, s.isLt, ↓reduceDIte, boolToZ2_z2ToBool]
    simp_rw [hterm_new, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hInOld r]
    have hΦr : Φ z r = ∑ s : Fin N', Φ (Pi.single s 1) r * z s := by
      conv_lhs => rw [pi_eq_sum_single z, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hΦr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  · -- Gate part: identical!
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (Fin.natAdd N' j).1 < N' := by simp
    have hsub : (⟨(Fin.natAdd N' j).1 - N', by omega⟩ : Fin g) = j :=
      Fin.ext (by simp)
    simp only [MCAffine.pullback, hnot, ↓reduceDIte, hsub, hGate j]

lemma mcProgram_pullback_wires {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ} (P : MCProgram N m) (z : Fin N' → ZMod 2),
      (∀ s : Fin N', (P.pullback Φ).wireZ2 (Fin.castAdd m s) z = z s) ∧
      (∀ j : Fin m, (P.pullback Φ).wireZ2 (Fin.natAdd N' j) z = P.wireZ2 (Fin.natAdd N j) (Φ z))
  | 0, .empty, z => by
      constructor
      · intro s; simp [MCProgram.pullback, MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool]
      · intro j; exact Fin.elim0 j
  | g + 1, .gate prev line, z => by
      have ih := mcProgram_pullback_wires Φ prev z
      have hInOld : ∀ r : Fin N,
          boolToZ2 (prev.allWires (fun i => z2ToBool (Φ z i)) (Fin.castAdd g r)) = Φ z r := by
        intro r
        have h := mcProgram_input_wire_eq prev r (Φ z)
        exact h
      have hInNew : ∀ s : Fin N',
          boolToZ2 ((prev.pullback Φ).allWires (fun i => z2ToBool (z i)) (Fin.castAdd g s)) = z s :=
        ih.1
      have hGate : ∀ j : Fin g,
          (prev.pullback Φ).allWires (fun i => z2ToBool (z i)) (Fin.natAdd N' j) =
          prev.allWires (fun i => z2ToBool (Φ z i)) (Fin.natAdd N j) := by
        intro j
        have hj := ih.2 j
        unfold MCProgram.wireZ2 at hj
        have h1 : z2ToBool (boolToZ2 ((prev.pullback Φ).allWires (fun i => z2ToBool (z i)) (Fin.natAdd N' j))) =
            z2ToBool (boolToZ2 (prev.allWires (fun i => z2ToBool (Φ z i)) (Fin.natAdd N j))) :=
          congrArg z2ToBool hj
        simpa [z2ToBool_boolToZ2] using h1
      constructor
      · intro s
        have hcast : Fin.castAdd (g + 1) s = (Fin.castAdd g s).castSucc := Fin.ext rfl
        simp only [MCProgram.pullback, MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
        exact ih.1 s
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · -- New gate output at Fin.last g
          have hL1 : Fin.natAdd N' (Fin.last g) = Fin.last (N' + g) := Fin.ext (by simp)
          have hL2 : Fin.natAdd N (Fin.last g) = Fin.last (N + g) := Fin.ext (by simp)
          rw [hL1, hL2]
          unfold MCProgram.wireZ2
          change boolToZ2 (Fin.snoc (α := fun _ => Bool)
            ((prev.pullback Φ).allWires (fun i => z2ToBool (z i)))
            ((line.lhs.pullback Φ).eval ((prev.pullback Φ).allWires (fun i => z2ToBool (z i))) &&
             (line.rhs.pullback Φ).eval ((prev.pullback Φ).allWires (fun i => z2ToBool (z i))))
            (Fin.last (N' + g))) =
            boolToZ2 (Fin.snoc (α := fun _ => Bool)
            (prev.allWires (fun i => z2ToBool (Φ z i)))
            (line.lhs.eval (prev.allWires (fun i => z2ToBool (Φ z i))) &&
             line.rhs.eval (prev.allWires (fun i => z2ToBool (Φ z i))))
            (Fin.last (N + g)))
          rw [Fin.snoc_last, Fin.snoc_last, boolToZ2_and, boolToZ2_and]
          simp only [MCAffine.eval, boolToZ2_z2ToBool]
          rw [mcAffine_pullback_evalZ2 Φ line.lhs z _ _ hInOld hInNew hGate,
              mcAffine_pullback_evalZ2 Φ line.rhs z _ _ hInOld hInNew hGate]
        · intro j'
          have hC1 : Fin.natAdd N' j'.castSucc = (Fin.natAdd N' j').castSucc := Fin.ext rfl
          have hC2 : Fin.natAdd N j'.castSucc = (Fin.natAdd N j').castSucc := Fin.ext rfl
          rw [hC1, hC2]
          simp only [MCProgram.pullback, MCProgram.wireZ2, MCProgram.allWires, Fin.snoc_castSucc]
          exact ih.2 j'


/-- **General Single-Level Harmonic Peeling Lemma:**
Suppose on a subspace `V₀ ≤ 𝔽₂^N`, every wire of `P` has degree `≤ d + 1`, and whenever the
first wire of `P` exceeding degree `d` on a subspace `V ≤ V₀` is multiplied from two
degree-`≤ d` operands `u, v`, there exists a sub-subspace `V₁ ≤ V` of codimension drop `≤ c`
on which that wire drops to degree `≤ d`. Then ALL wires of `P` drop simultaneously to
degree `≤ d` on a subspace `V* ≤ V₀` of codimension drop `≤ c * degQuotDimOn P d V₀`. -/
theorem guitar_harmonics_peel_one_level {N m : ℕ} (P : MCProgram N m) (d c : ℕ)
    (hd : 1 ≤ d)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hstep : ∀ (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (g : ℕ) (hg : g < m),
      V ≤ V₀ →
      (∀ k < N + g, ∀ hk : k < N + m, IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1)) →
      ¬ IsDegLe d (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) →
      ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
        V₁ ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ c ∧
        IsDegLe d (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1)) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      V ≤ V₀ ∧
      Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V ≤ c * degQuotDimOn P d V₀ ∧
      ∀ i : Fin (N + m), IsDegLe d (fun x : V => P.wireZ2 i x.1) := by
  classical
  have hgen : ∀ (t : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      V ≤ V₀ → degQuotDimOn P d V ≤ t →
      ∃ V' : Submodule (ZMod 2) (Fin N → ZMod 2),
        V' ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V' ≤ c * t ∧
        ∀ i : Fin (N + m), IsDegLe d (fun x : V' => P.wireZ2 i x.1) := by
    intro t
    induction t with
    | zero =>
        intro V _ ht0
        refine ⟨V, le_rfl, by omega, fun i => ?_⟩
        have hbot : Submodule.span (ZMod 2)
            (Set.range fun j : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 j x.1)) = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht0)
        have hmem : Submodule.Quotient.mk (p := degLeSubmodule V d)
            (fun x : V => P.wireZ2 i x.1) ∈ (⊥ : Submodule (ZMod 2) _) := by
          rw [← hbot]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
        exact hmem
    | succ t ih =>
        intro V hV_le ht
        by_cases hall : ∀ i : Fin (N + m), IsDegLe d (fun x : V => P.wireZ2 i x.1)
        · exact ⟨V, le_rfl, by omega, hall⟩
        · have hex : ∃ k : ℕ, ∃ hk : k < N + m,
              ¬ IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := by
            push Not at hall; rcases hall with ⟨i, hi⟩; exact ⟨i.1, i.isLt, hi⟩
          let k₀ := Nat.find hex
          rcases Nat.find_spec hex with ⟨hk₀_lt, hk₀_not⟩
          have hk₀_min : ∀ k < k₀, ∀ hk : k < N + m,
              IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := by
            intro k hlt hk; by_contra hnot; exact Nat.find_min hex hlt ⟨hk, hnot⟩
          have hk₀_ge : N ≤ k₀ := by
            by_contra hltN
            push Not at hltN
            apply hk₀_not
            have heq : (fun x : V => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                (coordLin ⟨k₀, hltN⟩).comp V.subtype := funext fun x =>
              mcProgram_input_wire_eq P ⟨k₀, hltN⟩ x.1
            rw [heq]; exact isDegLe_linear d hd _
          let g := k₀ - N
          have hg_lt : g < m := by omega
          have hNg : (⟨N + g, by omega⟩ : Fin (N + m)) = ⟨k₀, hk₀_lt⟩ := Fin.ext (by dsimp only [g]; omega)
          have hnot_g : ¬ IsDegLe d (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
            rwa [hNg]
          have hmin_g : ∀ k < N + g, ∀ hk : k < N + m,
              IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := fun k hlt hk =>
            hk₀_min k (by omega) hk
          obtain ⟨V₁, hV₁_le, hV₁_codim, hV₁_yes⟩ := hstep V g hg_lt hV_le hmin_g hnot_g
          have hdrop := degQuotDimOn_strict_drop P d hV₁_le ⟨N + g, by omega⟩ hnot_g hV₁_yes
          obtain ⟨V₂, hV₂_le, hV₂_codim, hV₂_deg⟩ := ih V₁ (le_trans hV₁_le hV_le) (by omega)
          refine ⟨V₂, le_trans hV₂_le hV₁_le, ?_, hV₂_deg⟩
          have hd1 : Module.finrank (ZMod 2) V₁ ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
          have hd2 : Module.finrank (ZMod 2) V₂ ≤ Module.finrank (ZMod 2) V₁ := Submodule.finrank_mono hV₂_le
          calc Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₂
              = (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁) +
                (Module.finrank (ZMod 2) V₁ - Module.finrank (ZMod 2) V₂) := by omega
            _ ≤ c + c * t := Nat.add_le_add hV₁_codim hV₂_codim
            _ = c * (t + 1) := by ring
  exact hgen (degQuotDimOn P d V₀) V₀ le_rfl le_rfl

/-- An `MCProgram` is *affine-stepped above degree 3* if every gate wire that exceeds degree `3`
has at least one affine (`IsDegLe 1`) operand (while degree-3 gates remain completely unrestricted!). -/
def IsAffineSteppedAbove3 {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (IsDegLe 1 (fun x : Fin N → ZMod 2 =>
          boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       IsDegLe 1 (fun x : Fin N → ZMod 2 =>
          boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- An affine (`IsDegLe 1`) function `f : E → 𝔽₂` has vanishing polar form, hence is `L x + c`
and becomes constant `c` on the codimension-`≤ 1` hyperplane `ker L`. -/
lemma isDegLe_one_iff_polarForm_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 1 f) :
    ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x : E, f x = L x + c := by
  apply (polarForm_eq_zero_iff_affine f).mp
  funext x y
  have h := congrFun (hf ![x, y]) 0
  change f2Deriv x (f2Deriv y f) 0 = 0 at h
  rw [f2Deriv_two_eq, zero_add, zero_add] at h
  exact h


/-- Left disjoint rank-`2r` quadratic `A_r(z) = ∑_{i < r} z_{2i} z_{2i+1}` on `𝔽₂^{4r}`. -/
def quadHalfLeft (r : ℕ) (z : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin r, z ⟨2 * i.1, by omega⟩ * z ⟨2 * i.1 + 1, by omega⟩

/-- Right disjoint rank-`2r` quadratic `B_r(z) = ∑_{i < r} z_{2r+2i} z_{2r+2i+1}` on `𝔽₂^{4r}`. -/
def quadHalfRight (r : ℕ) (z : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin r, z ⟨2 * r + 2 * i.1, by omega⟩ * z ⟨2 * r + 2 * i.1 + 1, by omega⟩

/-- The single degree-4 wire `w_r = A_r * B_r` on `𝔽₂^{4r}` witnessing the sharp Degree-4 Wall. -/
def deg4WallFn (r : ℕ) (z : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  quadHalfLeft r z * quadHalfRight r z

lemma quadHalfLeft_isDegLe_two (r : ℕ) : IsDegLe 2 (quadHalfLeft r) := by
  refine isDegLe_sum Finset.univ _ fun i _ => ?_
  exact isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin ⟨2 * i.1, by omega⟩))
    (isDegLe_linear 1 le_rfl (coordLin ⟨2 * i.1 + 1, by omega⟩))

lemma quadHalfRight_isDegLe_two (r : ℕ) : IsDegLe 2 (quadHalfRight r) := by
  refine isDegLe_sum Finset.univ _ fun i _ => ?_
  exact isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin ⟨2 * r + 2 * i.1, by omega⟩))
    (isDegLe_linear 1 le_rfl (coordLin ⟨2 * r + 2 * i.1 + 1, by omega⟩))

/-- Symplectic pairing involution `J_m` swapping each pair `(2k ↔ 2k+1)` on `𝔽₂^{2m}`. -/
def sympFlip (m : ℕ) : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) where
  toFun x i := if h : i.1 % 2 = 0 then x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩
  invFun x i := if h : i.1 % 2 = 0 then x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl
  left_inv x := by
    funext i
    by_cases h : i.1 % 2 = 0
    · have h1 : ¬ (i.1 + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (Nat.add_sub_cancel i.1 1))
    · have h1 : (i.1 - 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv x := by
    funext i
    by_cases h : i.1 % 2 = 0
    · have h1 : ¬ (i.1 + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (Nat.add_sub_cancel i.1 1))
    · have h1 : (i.1 - 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp only; omega))

lemma polarForm_sympQuad_eq_dotProduct_sympFlip (m : ℕ) (x y : Fin (2 * m) → ZMod 2) :
    polarForm (sympQuad (2 * m) m le_rfl) x y = dotProduct (sympFlip m x) y := by
  rw [polarForm_sympQuad]
  unfold dotProduct
  -- Pair off even and odd indices via equivalence Fin m × Fin 2 ≃ Fin (2 * m)
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨k, b⟩ => by
        apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · apply Fin.ext; dsimp only; omega
      right_inv := fun i => Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  have h0 : (2 * k.1 + (0 : Fin 2).1) % 2 = 0 := by simp
  have h1 : ¬ (2 * k.1 + (1 : Fin 2).1) % 2 = 0 := by simp
  have he0 : e (k, 0) = ⟨2 * k.1, by omega⟩ := Fin.ext (by simp [e])
  have he1 : e (k, 1) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by simp [e])
  rw [he0, he1]
  simp only [sympFlip, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Nat.mul_mod_right, ↓reduceDIte]
  have hodd : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
  simp only [hodd, ↓reduceDIte]
  have hsub : (⟨2 * k.1 + 1 - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel _ 1)
  rw [hsub]; ring

/-- Every totally isotropic subspace `Z ≤ 𝔽₂^{2m}` for `sympQuad (2m) m` has `dim Z ≤ m`. -/
lemma isotropic_finrank_le_half {m : ℕ}
    (Z : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2))
    (hiso : ∀ x ∈ Z, ∀ y ∈ Z, polarForm (sympQuad (2 * m) m le_rfl) x y = 0) :
    Module.finrank (ZMod 2) Z ≤ m := by
  have hle : Z.map (sympFlip m).toLinearMap ≤ vecPerp Z := by
    rintro _ ⟨x, hx, rfl⟩ y hy
    change dotProduct y (sympFlip m x) = 0
    rw [dotProduct_comm, ← polarForm_sympQuad_eq_dotProduct_sympFlip]
    exact hiso x hx y hy
  have hdim1 : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) (Z.map (sympFlip m).toLinearMap) :=
    (LinearEquiv.finrank_map_eq (sympFlip m) Z).symm
  have hdim2 : Module.finrank (ZMod 2) (vecPerp Z) + Module.finrank (ZMod 2) Z = 2 * m :=
    finrank_vecPerp_add Z
  have hmono := Submodule.finrank_mono hle
  omega

/-- **[SHARP DEGREE-4 GUITAR-HARMONIC WALL — Lower Bound]:**
For EVERY `r ≥ 1`, EVERY linear subspace `K ≤ 𝔽₂^{4r}` of codimension `4r - finrank K < r`,
and EVERY affine shift `s ∈ 𝔽₂^{4r}`, the single degree-4 wire `deg4WallFn r = A_r * B_r`
restricted to `K + s` STILL has exact algebraic degree `4` (`¬ IsDegLe 3`).
Neither homogeneous nor affine parity cuts can drop its degree below `4` in fewer than `r` cuts! -/
theorem deg4_wall_affine_subspace_resists_lt_r_cuts {r : ℕ} (hr1 : 1 ≤ r)
    (K : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2))
    (hcodim : 4 * r - Module.finrank (ZMod 2) K < r)
    (s : Fin (4 * r) → ZMod 2) :
    ¬ IsDegLe 3 (fun x : K => deg4WallFn r (x.1 + s)) := by
  -- Left/right half projections πL, πR : 𝔽₂^{4r} →ₗ 𝔽₂^{2r}
  let πL : (Fin (4 * r) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * r) → ZMod 2) :=
    { toFun := fun z i => z ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let πR : (Fin (4 * r) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * r) → ZMod 2) :=
    { toFun := fun z i => z ⟨2 * r + i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hAL : ∀ z, quadHalfLeft r z = sympQuad (2 * r) r le_rfl (πL z) := fun _ => rfl
  have hBR : ∀ z, quadHalfRight r z = sympQuad (2 * r) r le_rfl (πR z) := fun _ => rfl
  have hAB_sum : ∀ z : Fin (4 * r) → ZMod 2,
      quadHalfLeft r z + quadHalfRight r z = sympQuad (4 * r) (2 * r) (by omega) z := by
    intro z
    unfold quadHalfLeft quadHalfRight sympQuad
    have h2r : 2 * r = r + r := by omega
    rw [← Equiv.sum_comp (finCongr h2r.symm), Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd]
    exact congrArg₂ (· * ·)
      (congrArg z (Fin.ext (by dsimp only; omega)))
      (congrArg z (Fin.ext (by dsimp only; omega)))
  -- Helper: isotropic dimension bounds for A_r, B_r, (A_r ∧ B_r), and A_r + B_r
  have hkerL_dim : Module.finrank (ZMod 2) (LinearMap.ker πL) = 2 * r := by
    have hsurj : Function.Surjective πL := fun v =>
      ⟨fun i => if h : i.1 < 2 * r then v ⟨i.1, h⟩ else 0, by funext i; simp [πL, i.isLt]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker πL
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hkerR_dim : Module.finrank (ZMod 2) (LinearMap.ker πR) = 2 * r := by
    have hsurj : Function.Surjective πR := fun v =>
      ⟨fun i => if h : 2 * r ≤ i.1 then v ⟨i.1 - 2 * r, by omega⟩ else 0,
       by funext i; simp [πR]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker πR
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hiso_A : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 3 * r := by
    intro Z hZ
    have himg : Module.finrank (ZMod 2) (Z.map πL) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πL) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZ x hx y hy
      rwa [show quadHalfLeft r = fun z => sympQuad (2 * r) r le_rfl (πL z) from funext hAL,
           polarForm_comp_linear] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker (πL.domRestrict Z)
    have hrg : LinearMap.range (πL.domRestrict Z) = Z.map πL := by
      ext y; simp [Submodule.mem_map]
    have hker_le : (LinearMap.ker (πL.domRestrict Z)).map Z.subtype ≤ LinearMap.ker πL := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (πL.domRestrict Z)) ≤ 2 * r := by
      rw [← Submodule.finrank_map_subtype_eq Z _]
      exact le_trans (Submodule.finrank_mono hker_le) (le_of_eq hkerL_dim)
    rw [hrg] at hrn
    omega
  have hiso_B : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfRight r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 3 * r := by
    intro Z hZ
    have himg : Module.finrank (ZMod 2) (Z.map πR) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πR) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZ x hx y hy
      rwa [show quadHalfRight r = fun z => sympQuad (2 * r) r le_rfl (πR z) from funext hBR,
           polarForm_comp_linear] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker (πR.domRestrict Z)
    have hrg : LinearMap.range (πR.domRestrict Z) = Z.map πR := by
      ext y; simp [Submodule.mem_map]
    have hker_le : (LinearMap.ker (πR.domRestrict Z)).map Z.subtype ≤ LinearMap.ker πR := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (πR.domRestrict Z)) ≤ 2 * r := by
      rw [← Submodule.finrank_map_subtype_eq Z _]
      exact le_trans (Submodule.finrank_mono hker_le) (le_of_eq hkerR_dim)
    rw [hrg] at hrn
    omega
  have hiso_both : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r) x y = 0) →
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfRight r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 2 * r := by
    intro Z hZA hZB
    have himgL : Module.finrank (ZMod 2) (Z.map πL) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πL) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZA x hx y hy
      rwa [show quadHalfLeft r = fun z => sympQuad (2 * r) r le_rfl (πL z) from funext hAL,
           polarForm_comp_linear] at h
    have himgR : Module.finrank (ZMod 2) (Z.map πR) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πR) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZB x hx y hy
      rwa [show quadHalfRight r = fun z => sympQuad (2 * r) r le_rfl (πR z) from funext hBR,
           polarForm_comp_linear] at h
    -- πR is injective on Z ⊓ ker πL because πL z = 0 ∧ πR z = 0 → z = 0!
    let K_L : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2) := Z ⊓ LinearMap.ker πL
    have hker_inj : Function.Injective (πR.domRestrict K_L) := by
      intro x₁ x₂ h
      apply Subtype.ext
      funext i
      by_cases hi : i.1 < 2 * r
      · have h1 : πL x₁.1 ⟨i.1, hi⟩ = 0 := congrFun x₁.2.2 ⟨i.1, hi⟩
        have h2 : πL x₂.1 ⟨i.1, hi⟩ = 0 := congrFun x₂.2.2 ⟨i.1, hi⟩
        exact h1.trans h2.symm
      · have hR := congrFun h ⟨i.1 - 2 * r, by omega⟩
        simp only [LinearMap.domRestrict_apply, πR, LinearMap.coe_mk, AddHom.coe_mk] at hR
        have hi_eq : (⟨2 * r + (i.1 - 2 * r), by omega⟩ : Fin (4 * r)) = i :=
          Fin.ext (by dsimp only; omega)
        rwa [hi_eq] at hR
    have hker_le_R : LinearMap.range (πR.domRestrict K_L) ≤ Z.map πR := by
      rintro _ ⟨x, rfl⟩; exact ⟨x.1, x.2.1, rfl⟩
    have hker_dim : Module.finrank (ZMod 2) K_L ≤ r := by
      have heq : Module.finrank (ZMod 2) K_L = Module.finrank (ZMod 2) (LinearMap.range (πR.domRestrict K_L)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (πR.domRestrict K_L)
        rw [LinearMap.ker_eq_bot.mpr hker_inj, finrank_bot, add_zero] at hrn
        exact hrn.symm
      rw [heq]
      exact le_trans (Submodule.finrank_mono hker_le_R) himgR
    have hrn := LinearMap.finrank_range_add_finrank_ker (πL.domRestrict Z)
    have hrg : LinearMap.range (πL.domRestrict Z) = Z.map πL := by
      ext y; simp [Submodule.mem_map]
    have hker_eq : (LinearMap.ker (πL.domRestrict Z)).map Z.subtype = K_L := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, K_L, Submodule.mem_inf]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨hxZ, hxL⟩; exact ⟨⟨x, hxZ⟩, hxL, rfl⟩
    have hker_dim2 : Module.finrank (ZMod 2) (LinearMap.ker (πL.domRestrict Z)) = Module.finrank (ZMod 2) K_L := by
      rw [← hker_eq]
      exact (Submodule.finrank_map_subtype_eq Z _).symm
    rw [hrg, hker_dim2] at hrn
    omega
  have hiso_AB : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r + quadHalfRight r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 2 * r := by
    intro Z hZ
    have hfn : quadHalfLeft r + quadHalfRight r = sympQuad (4 * r) (2 * r) (by omega) := funext hAB_sum
    -- Cast Fin (4 * r) to Fin (2 * (2 * r)) via ring equality
    have h22 : 2 * (2 * r) = 4 * r := by ring
    let eCast : (Fin (4 * r) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (2 * r)) → ZMod 2) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr h22)
    have hsymp_cast : ∀ x y : Fin (4 * r) → ZMod 2,
        polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) (eCast x) (eCast y) =
        polarForm (quadHalfLeft r + quadHalfRight r) x y := fun x y => by
      rw [hfn, polarForm_sympQuad, polarForm_sympQuad]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [eCast, finCongr]
    have hdim := isotropic_finrank_le_half (Z.map eCast.toLinearMap) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) (eCast x) (eCast y) = 0
      rw [hsymp_cast x y]; exact hZ x hx y hy)
    rwa [LinearEquiv.finrank_map_eq] at hdim
  -- Main contradiction proof assuming IsDegLe 3 (fun x : K => deg4WallFn r (x.1 + s))
  intro hdeg3
  have hK_le : Module.finrank (ZMod 2) K ≤ 4 * r := by
    have := Submodule.finrank_le K; simpa [Module.finrank_fin_fun] using this
  -- Handle r = 1 directly: K has finrank 4, so K = ⊤, and deriv4Basis (w (· + s)) 0 1 2 3 = 1!
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    have hK_top : K = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hdeg3_all : IsDegLe 3 (fun z : Fin 4 → ZMod 2 => deg4WallFn 1 (z + s)) := by
      let eTop : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] K :=
        (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ K hK_top.symm)
      have heq : (fun z : Fin 4 → ZMod 2 => deg4WallFn 1 (z + s)) =
          fun z => (fun x : K => deg4WallFn 1 (x.1 + s)) (eTop z) := funext fun z => rfl
      rw [heq]
      exact isDegLe_comp_linear eTop.toLinearMap (f := fun x : K => deg4WallFn 1 (x.1 + s)) hdeg3
    have h0 := deriv4Basis_eq_zero_of_isDegLe3 hdeg3_all 0 1 2 3
    -- Expand deg4WallFn 1 (z + s) = (z0 + s0)(z1 + s1)(z2 + s2)(z3 + s3) = z0z1z2z3 + lower deg!
    have hcheck1 : ∀ s' : Fin 4 → ZMod 2,
        deriv4Basis (fun z : Fin 4 → ZMod 2 => deg4WallFn 1 (z + s')) 0 1 2 3 = 1 := by
      decide
    rw [hcheck1 s] at h0
    exact absurd h0 (by decide)
  · have hr2 : 2 ≤ r := by omega
    -- General case r ≥ 2: transport to Fin d → 𝔽₂ via basis of K and symplectic basis of A_r|_K
    let d := Module.finrank (ZMod 2) K
    let eK : (Fin d → ZMod 2) ≃ₗ[ZMod 2] K := (Module.finBasis (ZMod 2) K).equivFun.symm
    let u : (Fin d → ZMod 2) → ZMod 2 := fun z => quadHalfLeft r ((eK z).1 + s)
    let v : (Fin d → ZMod 2) → ZMod 2 := fun z => quadHalfRight r ((eK z).1 + s)
    have hu : IsDegLe 2 u := isDegLe_comp_affine (K.subtype.comp eK.toLinearMap) s (quadHalfLeft_isDegLe_two r)
    have hv : IsDegLe 2 v := isDegLe_comp_affine (K.subtype.comp eK.toLinearMap) s (quadHalfRight_isDegLe_two r)
    have huv : IsDegLe 3 (fun z => u z * v z) :=
      isDegLe_comp_linear eK.toLinearMap (f := fun x : K => deg4WallFn r (x.1 + s)) hdeg3
    obtain ⟨ρ, hρ, Φ, α, c₁, huΦ⟩ := symplectic_linear_basis d u hu
    let ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (4 * r) → ZMod 2) :=
      K.subtype.comp (eK.toLinearMap.comp Φ.toLinearMap)
    have hψ_inj : Function.Injective ψ :=
      Subtype.val_injective.comp (eK.injective.comp Φ.injective)
    have hψ_range : LinearMap.range ψ = K := by
      ext x
      simp only [LinearMap.mem_range, ψ, LinearMap.comp_apply, Submodule.subtype_apply]
      constructor
      · rintro ⟨y, rfl⟩; exact (eK (Φ y)).2
      · intro hx; exact ⟨Φ.symm (eK.symm ⟨x, hx⟩), by simp⟩
    let v' : (Fin d → ZMod 2) → ZMod 2 := fun y => v (Φ y)
    have hv' : IsDegLe 2 v' := isDegLe_comp_linear Φ.toLinearMap hv
    obtain ⟨β, c₂, hv'poly⟩ := isDegLe_two_eq_quad_add_affine hv'
    let b : Fin d → Fin d → ZMod 2 := polarMatrix v'
    let A : (Fin d → ZMod 2) → ZMod 2 := sympQuad d ρ hρ
    let B : (Fin d → ZMod 2) → ZMod 2 := fun y =>
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), b i j * y i * y j
    -- Relate polarForm (quadHalfLeft r) (ψ y₁) (ψ y₂) = polarForm A y₁ y₂
    -- and polarForm (quadHalfRight r) (ψ y₁) (ψ y₂) = polarForm v' y₁ y₂!
    have hpfA_ψ : ∀ y₁ y₂ : Fin d → ZMod 2,
        polarForm (quadHalfLeft r) (ψ y₁) (ψ y₂) = polarForm A y₁ y₂ := by
      intro y₁ y₂
      have h1 := polarForm_comp_affine ψ s (quadHalfLeft_isDegLe_two r) y₁ y₂
      have hfn : (fun z => quadHalfLeft r (ψ z + s)) = (A + fun z => α z) + fun _ => c₁ := funext huΦ
      rw [← h1, hfn, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const,
          add_zero, add_zero]
    have hpfB_ψ : ∀ y₁ y₂ : Fin d → ZMod 2,
        polarForm (quadHalfRight r) (ψ y₁) (ψ y₂) = polarForm v' y₁ y₂ := by
      intro y₁ y₂
      exact (polarForm_comp_affine ψ s (quadHalfRight_isDegLe_two r) y₁ y₂).symm
    -- Extract IsDegLe 3 (A * B) just as in Step A
    have hA_deg : IsDegLe 2 A := sympQuad_isDegLe_two hρ
    have hB_deg : IsDegLe 2 B := by
      refine isDegLe_sum Finset.univ _ fun i _ => isDegLe_sum _ _ fun j _ => ?_
      have h : (fun y : Fin d → ZMod 2 => b i j * y i * y j) =
          fun y => b i j * (coordLin i y * coordLin j y) := by funext y; simp [coordLin, mul_assoc]
      rw [h]
      exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
    have hAB_deg3 : IsDegLe 3 (fun y => A y * B y) := by
      have huv' : IsDegLe 3 (fun y => u (Φ y) * v' y) :=
        isDegLe_comp_linear Φ.toLinearMap (f := fun z => u z * v z) huv
      have hrest : IsDegLe 3 (fun y =>
          A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
          c₁ * B y + c₁ * β y + c₁ * c₂) :=
        isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
          (isDegLe_mul hA_deg (isDegLe_linear 1 le_rfl β))
          (isDegLe_mono (by omega) (isDegLe_smul c₂ hA_deg)))
          (isDegLe_mul (isDegLe_linear 1 le_rfl α) hB_deg))
          (isDegLe_mono (by omega) (isDegLe_mul (isDegLe_linear 1 le_rfl α) (isDegLe_linear 1 le_rfl β))))
          (isDegLe_smul c₂ (isDegLe_linear 3 (by omega) α)))
          (isDegLe_mono (by omega) (isDegLe_smul c₁ hB_deg)))
          (isDegLe_smul c₁ (isDegLe_linear 3 (by omega) β)))
          (isDegLe_const 3 _)
      have hAB_eq : (fun y => A y * B y) =
          (fun y => u (Φ y) * v' y) +
          (fun y => A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
            c₁ * B y + c₁ * β y + c₁ * c₂) := by
        funext y
        simp only [Pi.add_apply, huΦ y, hv'poly y]
        change A y * B y = (A y + α y + c₁) * (B y + β y + c₂) + _
        set R := A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
          c₁ * B y + c₁ * β y + c₁ * c₂
        have hexp : (A y + α y + c₁) * (B y + β y + c₂) = A y * B y + R := by dsimp only [R]; ring
        rw [hexp, add_assoc, zmod2_add_self, add_zero]
      rw [hAB_eq]; exact isDegLe_add huv' hrest
    have ⟨hnonpair, hpair⟩ := sympQuad_wedge_zero_extract hρ b hAB_deg3
    -- Case split on symplectic half-rank ρ = 0, 1, 2, ≥ 3!
    rcases ρ with _ | _ | _ | ρ'
    · -- Case ρ = 0: K is totally isotropic for A_r → dim K ≤ 3r, contradiction!
      have hK_iso : ∀ x ∈ K, ∀ y ∈ K, polarForm (quadHalfLeft r) x y = 0 := by
        intro x hx y hy
        rw [← hψ_range] at hx hy
        rcases hx with ⟨y₁, rfl⟩; rcases hy with ⟨y₂, rfl⟩
        rw [hpfA_ψ y₁ y₂, polarForm_sympQuad]; simp
      have := hiso_A K hK_iso
      omega
    · -- Case ρ = 1 (rank 2): Z = ψ({y | y 0 = 0 ∧ y 1 = 0}) has dim d - 2 and is isotropic for BOTH A_r and B_r!
      let Z0 : Submodule (ZMod 2) (Fin d → ZMod 2) :=
        LinearMap.ker (coordLin ⟨0, by omega⟩) ⊓ LinearMap.ker (coordLin ⟨1, by omega⟩)
      let Z := Z0.map ψ
      have hZ_dim : d - 2 ≤ Module.finrank (ZMod 2) Z := by
        have hinj : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) Z0 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (ψ.domRestrict Z0)
          have hrg : LinearMap.range (ψ.domRestrict Z0) = Z := by ext y; simp [Z, Submodule.mem_map]
          have hker0 : LinearMap.ker (ψ.domRestrict Z0) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro x hx; exact Subtype.ext (hψ_inj (by simpa using hx))
          rw [hrg, hker0, finrank_bot, add_zero] at hrn; exact hrn
        let π₂ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun y i => if i = 0 then y ⟨0, by omega⟩ else y ⟨1, by omega⟩
            map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
            map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker : LinearMap.ker π₂ = Z0 := by
          ext y; simp only [LinearMap.mem_ker, Z0, Submodule.mem_inf, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · intro hy; exact ⟨by simpa [π₂] using congrFun hy 0, by simpa [π₂] using congrFun hy 1⟩
          · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [π₂, h0, h1]
        have hrn := LinearMap.finrank_range_add_finrank_ker π₂
        have hrg : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
          have := Submodule.finrank_le (LinearMap.range π₂); simpa [Module.finrank_fin_fun] using this
        rw [hker, Module.finrank_fin_fun] at hrn; omega
      have hZ_isoA : ∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r) x y = 0 := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
        rw [hpfA_ψ y₁ y₂, polarForm_sympQuad]
        have h10 : y₁ ⟨0, by omega⟩ = 0 := hy₁.1
        have h11 : y₁ ⟨1, by omega⟩ = 0 := hy₁.2
        simp [h10, h11]
      have hZ_isoB : ∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfRight r) x y = 0 := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
        rw [hpfB_ψ y₁ y₂, polarForm_eq_sum_polarMatrix hv']
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hi : i.1 < 2
        · have : y₁ i = 0 := by
            have : i.1 = 0 ∨ i.1 = 1 := by omega
            rcases this with h0 | h1
            · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact hy₁.1
            · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact hy₁.2
          simp [this]
        · by_cases hj : j.1 < 2
          · have : y₂ j = 0 := by
              have : j.1 = 0 ∨ j.1 = 1 := by omega
              rcases this with h0 | h1
              · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; exact hy₂.1
              · rw [show j = ⟨1, by omega⟩ from Fin.ext h1]; exact hy₂.2
            simp [this]
          · -- Both i ≥ 2 and j ≥ 2: polarMatrix v' i j = 0 by hnonpair!
            have hbij : polarMatrix v' i j = 0 := by
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hnonpair ⟨0, by omega⟩ i j hij (by simp; omega) (by simp; omega)
                  (by simp; omega) (by simp; omega) (fun q ⟨hq, _⟩ => by omega)
              · exact polarForm_self v' _
              · rw [show polarMatrix v' i j = polarMatrix v' j i from polarForm_symm v' _ _]
                exact hnonpair ⟨0, by omega⟩ j i hji (by simp; omega) (by simp; omega)
                  (by simp; omega) (by simp; omega) (fun q ⟨hq, _⟩ => by omega)
            rw [hbij, mul_zero]
      have hle := hiso_both Z hZ_isoA hZ_isoB
      omega
    · -- Case ρ = 2 (rank 4): Z = ψ({y | y 0..3 = 0}) has dim d - 4 and is orthogonal under A_r + B_r to ALL of K!
      let Z0 : Submodule (ZMod 2) (Fin d → ZMod 2) :=
        { carrier := { y | ∀ i : Fin 4, y ⟨i.1, by omega⟩ = 0 }
          zero_mem' := fun _ => rfl
          add_mem' := fun h1 h2 i => by simp [h1 i, h2 i]
          smul_mem' := fun c _ h i => by simp [h i] }
      let Z := Z0.map ψ
      have hZ_dim : d - 4 ≤ Module.finrank (ZMod 2) Z := by
        have hinj : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) Z0 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (ψ.domRestrict Z0)
          have hrg : LinearMap.range (ψ.domRestrict Z0) = Z := by ext y; simp [Z, Submodule.mem_map]
          have hker0 : LinearMap.ker (ψ.domRestrict Z0) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro x hx; exact Subtype.ext (hψ_inj (by simpa using hx))
          rw [hrg, hker0, finrank_bot, add_zero] at hrn; exact hrn
        rw [hinj]
        let π₄ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
          { toFun := fun y i => y ⟨i.1, by omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hker : LinearMap.ker π₄ = Z0 := by
          ext y; simp only [LinearMap.mem_ker, Z0, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
          exact ⟨fun h i => congrFun h i, fun h => funext h⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker π₄
        have hrg : Module.finrank (ZMod 2) (LinearMap.range π₄) ≤ 4 := by
          have := Submodule.finrank_le (LinearMap.range π₄); simpa [Module.finrank_fin_fun] using this
        rw [hker, Module.finrank_fin_fun] at hrn; omega
      -- Every z ∈ Z satisfies polarForm (A_r + B_r) z w = 0 for ALL w ∈ K!
      have hZ_perp_K : ∀ z ∈ Z, ∀ w ∈ K, polarForm (quadHalfLeft r + quadHalfRight r) z w = 0 := by
        rintro _ ⟨y₁, hy₁, rfl⟩ w hw
        rw [← hψ_range] at hw
        rcases hw with ⟨y₂, rfl⟩
        rw [polarForm_add_fn, hpfA_ψ y₁ y₂, hpfB_ψ y₁ y₂]
        have hA0 : polarForm A y₁ y₂ = 0 := by
          rw [polarForm_sympQuad, Fin.sum_univ_two]
          have h0 : y₁ ⟨0, by omega⟩ = 0 := hy₁ 0
          have h1 : y₁ ⟨1, by omega⟩ = 0 := hy₁ 1
          have h2 : y₁ ⟨2, by omega⟩ = 0 := hy₁ 2
          have h3 : y₁ ⟨3, by omega⟩ = 0 := hy₁ 3
          simp [h0, h1, h2, h3]
        have hB0 : polarForm v' y₁ y₂ = 0 := by
          rw [polarForm_eq_sum_polarMatrix hv']
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases hi : i.1 < 4
          · have : y₁ i = 0 := by
              have hi_eq : i = ⟨(⟨i.1, hi⟩ : Fin 4).1, by omega⟩ := Fin.ext rfl
              rw [hi_eq]; exact hy₁ ⟨i.1, hi⟩
            simp [this]
          · -- i ≥ 4: polarMatrix v' i j = 0 for ALL j (by Step A's rank-4 outside-support vanishing!)
            have hbij : polarMatrix v' i j = 0 := by
              have hout : ∀ s' t' : Fin d, s' < t' → 4 ≤ t'.1 → b s' t' = 0 := by
                intro s' t' hst ht4
                have hnp : ∀ q : Fin 2, ¬ (s'.1 = 2 * q.1 ∧ t'.1 = 2 * q.1 + 1) := by
                  intro q ⟨_, hq⟩; omega
                by_cases hs01 : s'.1 = 0 ∨ s'.1 = 1
                · exact hnonpair ⟨1, by omega⟩ s' t' hst (by simp; omega) (by simp; omega)
                    (by simp; omega) (by simp; omega) hnp
                · exact hnonpair ⟨0, by omega⟩ s' t' hst (by simp; omega) (by simp; omega)
                    (by simp; omega) (by simp; omega) hnp
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hout i j hij (by have : i.1 < j.1 := hij; omega)
              · exact polarForm_self v' _
              · rw [show polarMatrix v' i j = polarMatrix v' j i from polarForm_symm v' _ _]
                exact hout j i hji (by omega)
            rw [hbij, mul_zero]
        rw [hA0, hB0, add_zero]
      -- Since A_r + B_r is nondegenerate on 𝔽₂^{4r}, finrank Z ≤ 4r - finrank K!
      have h22 : 2 * (2 * r) = 4 * r := by ring
      let eCast : (Fin (4 * r) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (2 * r)) → ZMod 2) :=
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr h22)
      have hZ_le_perp : (Z.map eCast.toLinearMap).map (sympFlip (2 * r)).toLinearMap ≤
          vecPerp (K.map eCast.toLinearMap) := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨w, hw, rfl⟩
        change dotProduct (eCast w) (sympFlip (2 * r) (eCast z)) = 0
        rw [dotProduct_comm, ← polarForm_sympQuad_eq_dotProduct_sympFlip]
        have hfn : quadHalfLeft r + quadHalfRight r = sympQuad (4 * r) (2 * r) (by omega) := funext hAB_sum
        have heq : polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) (eCast z) (eCast w) =
            polarForm (quadHalfLeft r + quadHalfRight r) z w := by
          rw [hfn, polarForm_sympQuad, polarForm_sympQuad]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [eCast, finCongr]
        rw [heq]; exact hZ_perp_K z hz w hw
      have hZ_le_codim : Module.finrank (ZMod 2) Z ≤ 4 * r - d := by
        have h1 : Module.finrank (ZMod 2) Z =
            Module.finrank (ZMod 2) ((Z.map eCast.toLinearMap).map (sympFlip (2 * r)).toLinearMap) := by
          rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
        have h2 : Module.finrank (ZMod 2) (vecPerp (K.map eCast.toLinearMap)) +
            Module.finrank (ZMod 2) (K.map eCast.toLinearMap) = 2 * (2 * r) :=
          finrank_vecPerp_add _
        rw [LinearEquiv.finrank_map_eq] at h2
        have h3 := Submodule.finrank_mono hZ_le_perp
        omega
      omega
    · -- Case ρ = ρ' + 3 ≥ 3: polarMatrix v' = c0 • polarMatrix A (c0 = 0 or 1)!
      have hall_nonpair : ∀ s' t' : Fin d, s' < t' →
          (∀ q : Fin (ρ' + 3), ¬ (s'.1 = 2 * q.1 ∧ t'.1 = 2 * q.1 + 1)) → b s' t' = 0 := by
        intro s' t' hst hnp
        have hp_ex : ∃ p : Fin (ρ' + 3),
            s'.1 ≠ 2 * p.1 ∧ s'.1 ≠ 2 * p.1 + 1 ∧ t'.1 ≠ 2 * p.1 ∧ t'.1 ≠ 2 * p.1 + 1 := by
          by_cases h0 : s'.1 ≠ 0 ∧ s'.1 ≠ 1 ∧ t'.1 ≠ 0 ∧ t'.1 ≠ 1
          · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
          · by_cases h1 : s'.1 ≠ 2 ∧ s'.1 ≠ 3 ∧ t'.1 ≠ 2 ∧ t'.1 ≠ 3
            · exact ⟨⟨1, by omega⟩, by simpa using h1⟩
            · exact ⟨⟨2, by omega⟩, by simp; omega⟩
        rcases hp_ex with ⟨p, h1, h2, h3, h4⟩
        exact hnonpair p s' t' hst h1 h2 h3 h4 hnp
      let c0 : ZMod 2 := b ⟨0, by omega⟩ ⟨1, by omega⟩
      have hall_pair : ∀ q : Fin (ρ' + 3),
          b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = c0 := by
        intro q
        by_cases hq0 : q.1 = 0
        · have h1 : (⟨2 * q.1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext (by simp [hq0])
          have h2 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) = ⟨1, by omega⟩ := Fin.ext (by simp [hq0])
          rw [h1, h2]
        · exact (hpair ⟨0, by omega⟩ q (by change 0 < q.1; omega)).symm
      -- Show polarMatrix v' i j = c0 * polarMatrix A i j for ALL i, j!
      have hmat_eq : ∀ i j : Fin d, polarMatrix v' i j = c0 * polarMatrix A i j := by
        -- Compute polarMatrix A i j directly
        have hpmA : ∀ i j : Fin d, i < j →
            polarMatrix A i j = if (∃ q : Fin (ρ' + 3), i.1 = 2 * q.1 ∧ j.1 = 2 * q.1 + 1) then 1 else 0 := by
          intro i j hij
          unfold polarMatrix A
          rw [polarForm_sympQuad]
          by_cases hex : ∃ q : Fin (ρ' + 3), i.1 = 2 * q.1 ∧ j.1 = 2 * q.1 + 1
          · simp only [hex, ↓reduceIte]
            rcases hex with ⟨q, hi, hj⟩
            rw [Finset.sum_eq_single q]
            · have hi' : (⟨2 * q.1, by omega⟩ : Fin d) = i := Fin.ext hi.symm
              have hj' : (⟨2 * q.1 + 1, by omega⟩ : Fin d) = j := Fin.ext hj.symm
              rw [hi', hj']; simp [ne_of_lt hij]
            · intro q' _ hq'q
              have hne : q'.1 ≠ q.1 := fun h => hq'q (Fin.ext h)
              have h1 : (⟨2 * q'.1, by omega⟩ : Fin d) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
              have h2 : (⟨2 * q'.1 + 1, by omega⟩ : Fin d) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [Pi.single_apply, h1, h2]
            · intro h; exact absurd (Finset.mem_univ q) h
          · simp only [hex, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            by_cases h1 : (⟨2 * q.1, by omega⟩ : Fin d) = i
            · have h2 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) ≠ j := fun h =>
                hex ⟨q, (congrArg Fin.val h1).symm, (congrArg Fin.val h).symm⟩
              have h3 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) ≠ i := fun h => by
                have := congrArg Fin.val (h1.trans h.symm); simp at this
              simp [Pi.single_apply, h2, h3]
            · by_cases h3 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) = i
              · have h4 : (⟨2 * q.1, by omega⟩ : Fin d) ≠ j := fun h => by
                  have hlt : i.1 < j.1 := hij
                  have := congrArg Fin.val h3; have := congrArg Fin.val h; simp at *; omega
                simp [Pi.single_apply, h1, h4]
              · simp [Pi.single_apply, h1, h3]
        have hlt_eq : ∀ i j : Fin d, i < j → polarMatrix v' i j = c0 * polarMatrix A i j := by
          intro i j hij
          rw [hpmA i j hij]
          by_cases hex : ∃ q : Fin (ρ' + 3), i.1 = 2 * q.1 ∧ j.1 = 2 * q.1 + 1
          · simp only [hex, ↓reduceIte, mul_one]
            rcases hex with ⟨q, hi, hj⟩
            have hi' : i = ⟨2 * q.1, by omega⟩ := Fin.ext hi
            have hj' : j = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext hj
            calc polarMatrix v' i j
                = b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ := by
                    change b i j = b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
                    congr 1
              _ = c0 := hall_pair q
          · simp only [hex, ↓reduceIte, mul_zero]
            exact hall_nonpair i j hij (fun q hq => hex ⟨q, hq⟩)
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hlt_eq i j hij
        · simp [polarMatrix, polarForm_self]
        · rw [show polarMatrix v' i j = polarMatrix v' j i from polarForm_symm v' _ _,
              show polarMatrix A i j = polarMatrix A j i from polarForm_symm A _ _]
          exact hlt_eq j i hji
      have hpf_vA : ∀ y₁ y₂ : Fin d → ZMod 2, polarForm v' y₁ y₂ = c0 * polarForm A y₁ y₂ := by
        intro y₁ y₂
        rw [polarForm_eq_sum_polarMatrix hv', polarForm_eq_sum_polarMatrix hA_deg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmat_eq i j]; ring
      rcases zmod2_eq_zero_or_one c0 with hc0 | hc0
      · -- c0 = 0: K is totally isotropic for B_r → dim K ≤ 3r, contradiction!
        have hK_isoB : ∀ x ∈ K, ∀ y ∈ K, polarForm (quadHalfRight r) x y = 0 := by
          intro x hx y hy
          rw [← hψ_range] at hx hy
          rcases hx with ⟨y₁, rfl⟩; rcases hy with ⟨y₂, rfl⟩
          rw [hpfB_ψ y₁ y₂, hpf_vA y₁ y₂, hc0, zero_mul]
        have := hiso_B K hK_isoB
        omega
      · -- c0 = 1: K is totally isotropic for A_r + B_r → dim K ≤ 2r ≤ 3r, contradiction!
        have hK_isoAB : ∀ x ∈ K, ∀ y ∈ K, polarForm (quadHalfLeft r + quadHalfRight r) x y = 0 := by
          intro x hx y hy
          rw [← hψ_range] at hx hy
          rcases hx with ⟨y₁, rfl⟩; rcases hy with ⟨y₂, rfl⟩
          rw [polarForm_add_fn, hpfA_ψ y₁ y₂, hpfB_ψ y₁ y₂, hpf_vA y₁ y₂, hc0, one_mul, zmod2_add_self]
        have := hiso_AB K hK_isoAB
        omega



/-! ### 1B. Rectangular Bilinear Tensor Rank, Cyclic/Kronecker Submultiplicativity, & Perturbed Polarized Deg-2 Bridge -/

/-- Row-major equivalence `Fin p × Fin q ≃ Fin (p * q)`. -/
def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) :=
  finProdFinEquiv

/-- Row-major index `(i, j) ↦ i * q + j` in `Fin (p * q)`. -/
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) :=
  matRectIdxEquiv p q (i, j)

lemma matRectIdx_inj {p q : ℕ} {i₁ i₂ : Fin p} {j₁ j₂ : Fin q}
    (h : matRectIdx i₁ j₁ = matRectIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h' := (matRectIdxEquiv p q).injective h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- Flatten a rectangular `p × q` matrix over `𝔽₂`. -/
def matRectFlattenEquiv (p q : ℕ) :
    Matrix (Fin p) (Fin q) (ZMod 2) ≃ₗ[ZMod 2] (Fin (p * q) → ZMod 2) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

/-- Pack a rectangular matrix pair `(A, B) ∈ 𝔽₂^{p×k} × 𝔽₂^{k×q}` into `Fin (p * k + k * q) → 𝔽₂`. -/
def packMatRectPair (p k q : ℕ) :
    (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (p * k + k * q) → ZMod 2) where
  toFun pair idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl r => matRectFlattenEquiv p k pair.1 r
    | Sum.inr r => matRectFlattenEquiv k q pair.2 r
  invFun x :=
    ((matRectFlattenEquiv p k).symm (fun r => x (Fin.castAdd (k * q) r)),
     (matRectFlattenEquiv k q).symm (fun r => x (Fin.natAdd (p * k) r)))
  map_add' _ _ := by
    funext idx; simp only [Pi.add_apply]; cases finSumFinEquiv.symm idx <;> simp [map_add]
  map_smul' _ _ := by
    funext idx; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases finSumFinEquiv.symm idx <;> simp [map_smul]
  left_inv pair := by
    rcases pair with ⟨A, B⟩
    have hL : ∀ r : Fin (p * k),
        finSumFinEquiv.symm (Fin.castAdd (k * q) r) = Sum.inl r := fun r => by
      rw [← finSumFinEquiv_apply_left (m := p * k) (n := k * q), Equiv.symm_apply_apply]
    have hR : ∀ r : Fin (k * q),
        finSumFinEquiv.symm (Fin.natAdd (p * k) r) = Sum.inr r := fun r => by
      rw [← finSumFinEquiv_apply_right (m := p * k) (n := k * q), Equiv.symm_apply_apply]
    apply Prod.ext
    · ext i j
      change (match finSumFinEquiv.symm (Fin.castAdd (k * q) (matRectIdx i j)) with
        | Sum.inl r => matRectFlattenEquiv p k A r
        | Sum.inr r => matRectFlattenEquiv k q B r) = A i j
      rw [hL]; exact congrFun (congrFun ((matRectFlattenEquiv p k).left_inv A) i) j
    · ext i j
      change (match finSumFinEquiv.symm (Fin.natAdd (p * k) (matRectIdx i j)) with
        | Sum.inl r => matRectFlattenEquiv p k A r
        | Sum.inr r => matRectFlattenEquiv k q B r) = B i j
      rw [hR]; exact congrFun (congrFun ((matRectFlattenEquiv k q).left_inv B) i) j
  right_inv x := by
    funext idx
    cases h : finSumFinEquiv.symm idx with
    | inl r =>
        have hidx : idx = Fin.castAdd (k * q) r := by
          have h1 := congrArg finSumFinEquiv h
          rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at h1; exact h1
        rw [hidx]
        have hL : finSumFinEquiv.symm (Fin.castAdd (k * q) r) = Sum.inl r := by
          rw [← finSumFinEquiv_apply_left (m := p * k) (n := k * q), Equiv.symm_apply_apply]
        change (match finSumFinEquiv.symm (Fin.castAdd (k * q) r) with
          | Sum.inl s => matRectFlattenEquiv p k ((matRectFlattenEquiv p k).symm (fun t => x (Fin.castAdd (k * q) t))) s
          | Sum.inr s => matRectFlattenEquiv k q ((matRectFlattenEquiv k q).symm (fun t => x (Fin.natAdd (p * k) t))) s) =
          x (Fin.castAdd (k * q) r)
        rw [hL, LinearEquiv.apply_symm_apply]
    | inr r =>
        have hidx : idx = Fin.natAdd (p * k) r := by
          have h1 := congrArg finSumFinEquiv h
          rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at h1; exact h1
        rw [hidx]
        have hR : finSumFinEquiv.symm (Fin.natAdd (p * k) r) = Sum.inr r := by
          rw [← finSumFinEquiv_apply_right (m := p * k) (n := k * q), Equiv.symm_apply_apply]
        change (match finSumFinEquiv.symm (Fin.natAdd (p * k) r) with
          | Sum.inl s => matRectFlattenEquiv p k ((matRectFlattenEquiv p k).symm (fun t => x (Fin.castAdd (k * q) t))) s
          | Sum.inr s => matRectFlattenEquiv k q ((matRectFlattenEquiv k q).symm (fun t => x (Fin.natAdd (p * k) t))) s) =
          x (Fin.natAdd (p * k) r)
        rw [hR]
        exact congrFun ((matRectFlattenEquiv k q).apply_symm_apply (fun t => x (Fin.natAdd (p * k) t))) r

lemma packMatRectPair_symm_single_left {p k q : ℕ} (a : Fin p) (b : Fin k) :
    (packMatRectPair p k q).symm (Pi.single (M := fun _ => ZMod 2) (Fin.castAdd (k * q) (matRectIdx a b)) (1 : ZMod 2)) =
      (Matrix.single a b (1 : ZMod 2), 0) := by
  apply Prod.ext
  · ext i j
    change Pi.single (M := fun _ => ZMod 2) (Fin.castAdd (k * q) (matRectIdx a b)) (1 : ZMod 2)
      (Fin.castAdd (k * q) (matRectIdx i j)) = Matrix.single a b (1 : ZMod 2) i j
    simp only [Pi.single_apply, Fin.castAdd_inj, Matrix.single, Matrix.of_apply]
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : matRectIdx i j ≠ matRectIdx a b := fun heq => h (matRectIdx_inj heq)
      have hne' : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [hne, hne']
  · ext c d
    change Pi.single (M := fun _ => ZMod 2) (Fin.castAdd (k * q) (matRectIdx a b)) (1 : ZMod 2)
      (Fin.natAdd (p * k) (matRectIdx c d)) = 0
    have hne : Fin.natAdd (p * k) (matRectIdx c d) ≠ Fin.castAdd (k * q) (matRectIdx a b) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2)

lemma packMatRectPair_symm_single_right {p k q : ℕ} (c : Fin k) (d : Fin q) :
    (packMatRectPair p k q).symm (Pi.single (M := fun _ => ZMod 2) (Fin.natAdd (p * k) (matRectIdx c d)) (1 : ZMod 2)) =
      (0, Matrix.single c d (1 : ZMod 2)) := by
  apply Prod.ext
  · ext a b
    change Pi.single (M := fun _ => ZMod 2) (Fin.natAdd (p * k) (matRectIdx c d)) (1 : ZMod 2)
      (Fin.castAdd (k * q) (matRectIdx a b)) = 0
    have hne : Fin.castAdd (k * q) (matRectIdx a b) ≠ Fin.natAdd (p * k) (matRectIdx c d) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2)
  · ext i j
    change Pi.single (M := fun _ => ZMod 2) (Fin.natAdd (p * k) (matRectIdx c d)) (1 : ZMod 2)
      (Fin.natAdd (p * k) (matRectIdx i j)) = Matrix.single c d (1 : ZMod 2) i j
    simp only [Pi.single_apply, Fin.natAdd_inj, Matrix.single, Matrix.of_apply]
    by_cases h : i = c ∧ j = d
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : matRectIdx i j ≠ matRectIdx c d := fun heq => h (matRectIdx_inj heq)
      have hne' : ¬ (c = i ∧ d = j) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [hne, hne']

/-- Formal rectangular bilinear tensor decomposition of `⟨p, k, q⟩` over `𝔽₂` of rank `R`. -/
structure F2MMRectBilinearDecomp (p k q R : ℕ) : Type where
  U : Fin R → Matrix (Fin p) (Fin k) (ZMod 2)
  V : Fin R → Matrix (Fin k) (Fin q) (ZMod 2)
  W : Fin R → Matrix (Fin p) (Fin q) (ZMod 2)
  spec : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Formal rectangular bilinear tensor rank `R_{𝔽₂}(⟨p, k, q⟩)`. -/
noncomputable def f2MMRectTensorRank (p k q : ℕ) : ℕ :=
  sInf { R : ℕ | Nonempty (F2MMRectBilinearDecomp p k q R) }

lemma f2MMRectTensorRank_le_of_decomp {p k q R : ℕ} (D : F2MMRectBilinearDecomp p k q R) :
    f2MMRectTensorRank p k q ≤ R :=
  Nat.sInf_le ⟨D⟩

def f2MMRectBilinearDecomp_schoolbook (p k q : ℕ) : F2MMRectBilinearDecomp p k q (p * k * q) :=
  let e : Fin (p * k * q) ≃ Fin p × Fin k × Fin q :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin q)))).trans
      (Equiv.prodAssoc (Fin p) (Fin k) (Fin q))
  { U := fun t a b => if a = (e t).1 ∧ b = (e t).2.1 then 1 else 0
    V := fun t c d => if c = (e t).2.1 ∧ d = (e t).2.2 then 1 else 0
    W := fun t i j => if i = (e t).1 ∧ j = (e t).2.2 then 1 else 0
    spec := fun i j a b c d => by
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (e.symm (i, b, d))]
        · simp
        · intro t _ ht
          have hne : e t ≠ (i, b, d) := fun heq => ht (by rw [← heq, Equiv.symm_apply_apply])
          by_cases h1 : i = (e t).1 ∧ b = (e t).2.1
          · by_cases h2 : b = (e t).2.1 ∧ d = (e t).2.2
            · exact absurd (Prod.ext h1.1.symm (Prod.ext h1.2.symm h2.2.symm)) hne
            · simp [h2]
          · simp [h1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h1 : a = (e t).1 ∧ b = (e t).2.1
        · by_cases h2 : c = (e t).2.1 ∧ d = (e t).2.2
          · by_cases h3 : i = (e t).1 ∧ j = (e t).2.2
            · exact absurd ⟨h3.1.trans h1.1.symm, h1.2.trans h2.1.symm, h2.2.trans h3.2.symm⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

lemma f2MMTensorRank_eq_rect (n : ℕ) : f2MMTensorRank n = f2MMRectTensorRank n n n := by
  unfold f2MMTensorRank f2MMRectTensorRank
  congr 1; ext R; constructor
  · rintro ⟨D⟩; exact ⟨⟨D.U, D.V, D.W, D.spec⟩⟩
  · rintro ⟨D⟩; exact ⟨⟨D.U, D.V, D.W, D.spec⟩⟩

/-- Monotonicity of rectangular tensor rank in all three dimensions. -/
theorem f2MMRectTensorRank_mono {p₁ p₂ k₁ k₂ q₁ q₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hq : q₁ ≤ q₂) :
    f2MMRectTensorRank p₁ k₁ q₁ ≤ f2MMRectTensorRank p₂ k₂ q₂ := by
  have hne : { R : ℕ | Nonempty (F2MMRectBilinearDecomp p₂ k₂ q₂ R) }.Nonempty :=
    ⟨p₂ * k₂ * q₂, ⟨f2MMRectBilinearDecomp_schoolbook p₂ k₂ q₂⟩⟩
  have hmem : Nonempty (F2MMRectBilinearDecomp p₂ k₂ q₂ (f2MMRectTensorRank p₂ k₂ q₂)) := Nat.sInf_mem hne
  rcases hmem with ⟨D⟩
  exact f2MMRectTensorRank_le_of_decomp
    { U := fun t a b => D.U t (Fin.castLE hp a) (Fin.castLE hk b)
      V := fun t c d => D.V t (Fin.castLE hk c) (Fin.castLE hq d)
      W := fun t i j => D.W t (Fin.castLE hp i) (Fin.castLE hq j)
      spec := fun i j a b c d => by
        rw [D.spec]
        by_cases h : i = a ∧ b = c ∧ d = j <;> simp [h, Fin.castLE_inj] }

/-- Cyclic symmetry of rectangular matrix multiplication tensor rank:
`R_{𝔽₂}(⟨p, k, q⟩) = R_{𝔽₂}(⟨k, q, p⟩)`. -/
theorem f2MMRectTensorRank_cyclic (p k q : ℕ) :
    f2MMRectTensorRank p k q = f2MMRectTensorRank k q p := by
  have hle : ∀ a b c : ℕ, f2MMRectTensorRank a b c ≤ f2MMRectTensorRank b c a := by
    intro a b c
    have hne : { R : ℕ | Nonempty (F2MMRectBilinearDecomp b c a R) }.Nonempty :=
      ⟨b * c * a, ⟨f2MMRectBilinearDecomp_schoolbook b c a⟩⟩
    have hmem : Nonempty (F2MMRectBilinearDecomp b c a (f2MMRectTensorRank b c a)) := Nat.sInf_mem hne
    rcases hmem with ⟨D⟩
    exact f2MMRectTensorRank_le_of_decomp
      { U := fun t i j => D.W t j i
        V := fun t j l => D.U t j l
        W := fun t i l => D.V t l i
        spec := fun i l a' b' c' d' => by
          have hspec := D.spec b' a' c' d' l i
          have hsum : (∑ t : Fin (f2MMRectTensorRank b c a),
              D.W t b' a' * D.U t c' d' * D.V t l i) =
              ∑ t : Fin (f2MMRectTensorRank b c a),
              D.U t c' d' * D.V t l i * D.W t b' a' :=
            Finset.sum_congr rfl fun t _ => by ring
          rw [hsum, hspec]
          by_cases h : i = a' ∧ b' = c' ∧ d' = l
          · rcases h with ⟨rfl, rfl, rfl⟩; simp
          · have h' : ¬ (b' = c' ∧ d' = l ∧ i = a') := fun ⟨h1, h2, h3⟩ => h ⟨h3, h1, h2⟩
            simp [h, h'] }
  exact le_antisymm (hle p k q) (le_trans (hle k q p) (hle q p k))

/-- Kronecker submultiplicativity of rectangular matrix multiplication tensor rank over `𝔽₂`. -/
theorem f2MMRectTensorRank_kron_le (p₁ k₁ q₁ p₂ k₂ q₂ : ℕ) :
    f2MMRectTensorRank (p₁ * p₂) (k₁ * k₂) (q₁ * q₂) ≤
      f2MMRectTensorRank p₁ k₁ q₁ * f2MMRectTensorRank p₂ k₂ q₂ := by
  have hne1 : { R : ℕ | Nonempty (F2MMRectBilinearDecomp p₁ k₁ q₁ R) }.Nonempty :=
    ⟨p₁ * k₁ * q₁, ⟨f2MMRectBilinearDecomp_schoolbook p₁ k₁ q₁⟩⟩
  have hne2 : { R : ℕ | Nonempty (F2MMRectBilinearDecomp p₂ k₂ q₂ R) }.Nonempty :=
    ⟨p₂ * k₂ * q₂, ⟨f2MMRectBilinearDecomp_schoolbook p₂ k₂ q₂⟩⟩
  have hmem1 : Nonempty (F2MMRectBilinearDecomp p₁ k₁ q₁ (f2MMRectTensorRank p₁ k₁ q₁)) := Nat.sInf_mem hne1
  have hmem2 : Nonempty (F2MMRectBilinearDecomp p₂ k₂ q₂ (f2MMRectTensorRank p₂ k₂ q₂)) := Nat.sInf_mem hne2
  rcases hmem1 with ⟨D₁⟩
  rcases hmem2 with ⟨D₂⟩
  let R₁ := f2MMRectTensorRank p₁ k₁ q₁
  let R₂ := f2MMRectTensorRank p₂ k₂ q₂
  let eR : Fin (R₁ * R₂) ≃ Fin R₁ × Fin R₂ := finProdFinEquiv.symm
  let eP : Fin (p₁ * p₂) ≃ Fin p₁ × Fin p₂ := finProdFinEquiv.symm
  let eK : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  let eQ : Fin (q₁ * q₂) ≃ Fin q₁ × Fin q₂ := finProdFinEquiv.symm
  exact f2MMRectTensorRank_le_of_decomp
    { U := fun t a b => D₁.U (eR t).1 (eP a).1 (eK b).1 * D₂.U (eR t).2 (eP a).2 (eK b).2
      V := fun t c d => D₁.V (eR t).1 (eK c).1 (eQ d).1 * D₂.V (eR t).2 (eK c).2 (eQ d).2
      W := fun t i j => D₁.W (eR t).1 (eP i).1 (eQ j).1 * D₂.W (eR t).2 (eP i).2 (eQ j).2
      spec := fun i j a b c d => by
        rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
        have hfac : (∑ t₁ : Fin R₁, ∑ t₂ : Fin R₂,
            (D₁.U t₁ (eP a).1 (eK b).1 * D₂.U t₂ (eP a).2 (eK b).2) *
            (D₁.V t₁ (eK c).1 (eQ d).1 * D₂.V t₂ (eK c).2 (eQ d).2) *
            (D₁.W t₁ (eP i).1 (eQ j).1 * D₂.W t₂ (eP i).2 (eQ j).2)) =
            (∑ t₁ : Fin R₁, D₁.U t₁ (eP a).1 (eK b).1 * D₁.V t₁ (eK c).1 (eQ d).1 * D₁.W t₁ (eP i).1 (eQ j).1) *
            (∑ t₂ : Fin R₂, D₂.U t₂ (eP a).2 (eK b).2 * D₂.V t₂ (eK c).2 (eQ d).2 * D₂.W t₂ (eP i).2 (eQ j).2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => by ring
        simp only [Equiv.apply_symm_apply]
        rw [hfac, D₁.spec, D₂.spec]
        by_cases h : i = a ∧ b = c ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · have hnot : ¬ ((eP i).1 = (eP a).1 ∧ (eK b).1 = (eK c).1 ∧ (eQ d).1 = (eQ j).1) ∨
              ¬ ((eP i).2 = (eP a).2 ∧ (eK b).2 = (eK c).2 ∧ (eQ d).2 = (eQ j).2) := by
            by_contra hboth
            push Not at hboth
            apply h
            refine ⟨eP.injective (Prod.ext hboth.1.1 hboth.2.1),
              eK.injective (Prod.ext hboth.1.2.1 hboth.2.2.1),
              eQ.injective (Prod.ext hboth.1.2.2 hboth.2.2.2)⟩
          rcases hnot with h1 | h2
          · simp [h, h1]
          · simp [h, h2] }

/-- **Non-asymptotic Rectangular-to-Square Cube Inequality over `𝔽₂`:**
`R_{𝔽₂}(MM_{p * k * q}) ≤ (R_{𝔽₂}(MM_{p, k, q}))^3`. -/
theorem f2MMTensorRank_cube_le_rect (p k q : ℕ) :
    f2MMTensorRank (p * k * q) ≤ (f2MMRectTensorRank p k q) ^ 3 := by
  rw [f2MMTensorRank_eq_rect]
  have h1 := f2MMRectTensorRank_kron_le p k q k q p
  have h2 := f2MMRectTensorRank_kron_le (p * k) (k * q) (q * p) q p k
  have hc1 : f2MMRectTensorRank k q p = f2MMRectTensorRank p k q := (f2MMRectTensorRank_cyclic p k q).symm
  have hc2 : f2MMRectTensorRank q p k = f2MMRectTensorRank p k q := by
    rw [f2MMRectTensorRank_cyclic q p k]
  have hdim1 : k * q * p = p * k * q := by ring
  have hdim2 : q * p * k = p * k * q := by ring
  have hle : f2MMRectTensorRank (p * k * q) (k * q * p) (q * p * k) ≤ (f2MMRectTensorRank p k q) ^ 3 := by
    calc f2MMRectTensorRank (p * k * q) (k * q * p) (q * p * k)
        ≤ f2MMRectTensorRank (p * k) (k * q) (q * p) * f2MMRectTensorRank q p k := h2
      _ ≤ (f2MMRectTensorRank p k q * f2MMRectTensorRank k q p) * f2MMRectTensorRank q p k :=
          Nat.mul_le_mul_right _ h1
      _ = (f2MMRectTensorRank p k q) ^ 3 := by rw [hc1, hc2]; ring
  rwa [hdim1, hdim2] at hle

/-- **Perturbed Polarized Rectangular Degree-2 Bridge:**
If an `m`-AND degree-`≤ 2` circuit `C` on `𝔽₂^{p*k + k*q}` has outputs whose polar form
on `(e_A(a,b), e_B(c,d))` equals `if i = a ∧ b = c ∧ d = j then 1 else 0` (which holds
automatically when `C` computes `(X * Y) + f(X) + g(Y)` for ANY pure-`X` / pure-`Y` terms!),
then `R_{𝔽₂}(⟨p, k, q⟩) ≤ 2 * C.mcSize`. -/
theorem deg2_mc_polarized_f2mmRect_tensor_rank_le {p k q : ℕ}
    (C : MCCircuit (p * k + k * q) (p * q))
    (hdeg : IsDegLeProgram 2 C.program)
    (hpol : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
      polarForm (fun z : Fin (p * k + k * q) → ZMod 2 =>
          boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j)))
        (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1)
        (Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
      if i = a ∧ b = c ∧ d = j then 1 else 0) :
    f2MMRectTensorRank p k q ≤ 2 * C.mcSize := by
  obtain ⟨L₁, L₂, hspan⟩ := deg2_program_polarForm_span C.program hdeg
  choose wireCoeff hwireCoeff using hspan
  let cOut : Fin p → Fin q → Fin C.mcSize → ZMod 2 := fun i j t =>
    ∑ w : Fin (p * k + k * q + C.mcSize),
      boolToZ2 ((C.outputs (matRectIdx i j)).mask w) * wireCoeff w t
  have hout_pf : ∀ (i : Fin p) (j : Fin q) (x y : Fin (p * k + k * q) → ZMod 2),
      polarForm (fun z => boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j))) x y =
        ∑ t : Fin C.mcSize, cOut i j t * (L₁ t x * L₂ t y + L₂ t x * L₁ t y) := by
    intro i j x y
    let A := C.outputs (matRectIdx i j)
    have hfn : (fun z : Fin (p * k + k * q) → ZMod 2 =>
        boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j))) =
        (fun _ => boolToZ2 A.const) +
        (fun z => ∑ w : Fin (p * k + k * q + C.mcSize), boolToZ2 (A.mask w) * C.program.wireZ2 w z) := by
      funext z; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, A, MCProgram.wireZ2]
    rw [hfn, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    have hterm : ∀ w : Fin (p * k + k * q + C.mcSize),
        polarForm (fun z => boolToZ2 (A.mask w) * C.program.wireZ2 w z) x y =
        ∑ t : Fin C.mcSize, (boolToZ2 (A.mask w) * wireCoeff w t) * (L₁ t x * L₂ t y + L₂ t x * L₁ t y) := by
      intro w
      rw [polarForm_smul_fn, hwireCoeff w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
  let eA : Fin p → Fin k → (Fin (p * k + k * q) → ZMod 2) := fun a b =>
    Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1
  let eB : Fin k → Fin q → (Fin (p * k + k * q) → ZMod 2) := fun c d =>
    Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1
  let m := C.mcSize
  let e2 : Fin (2 * m) ≃ Fin 2 × Fin m := finProdFinEquiv.symm
  exact f2MMRectTensorRank_le_of_decomp
    { U := fun t a b => if (e2 t).1 = 0 then L₁ (e2 t).2 (eA a b) else L₂ (e2 t).2 (eA a b)
      V := fun t c d => if (e2 t).1 = 0 then L₂ (e2 t).2 (eB c d) else L₁ (e2 t).2 (eB c d)
      W := fun t i j => cOut i j (e2 t).2
      spec := fun i j a b c d => by
        rw [← hpol i j a b c d, hout_pf i j (eA a b) (eB c d)]
        rw [← Equiv.sum_comp e2.symm]
        simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
          Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring }

/-! ## Section 2: [FRONTIER A ADVANCE] Polarized Constraint Splitting & Orthogonal-Pair Step B (`k = n - ⌈√(2h)⌉`, `1/8 → 1/4`) -/

/-! ### 2.1 Exact Natural-Number Counting over `GL_n(𝔽₂)` -/

/-- Invertible `n × n` matrices over `𝔽₂` (equivalently `det = 1`). -/
abbrev GL2 (n : ℕ) : Type := { g : Matrix (Fin n) (Fin n) (ZMod 2) // g.det = 1 }

lemma gl2_isUnit_det {n : ℕ} (g : GL2 n) : IsUnit g.1.det := by
  rw [g.2]; exact isUnit_one

lemma gl2_det_transpose_inv {n : ℕ} (g : GL2 n) : (g.1ᵀ)⁻¹.det = 1 := by
  rw [Matrix.det_nonsing_inv, Matrix.det_transpose, g.2]
  simp

/-- Involution `g ↦ (gᵀ)⁻¹` on `GL2 n` pairing orthogonal dual bases `g e_i ⊥ (gᵀ)⁻¹ e_j` (`i ≠ j`). -/
noncomputable def gl2DualEquiv (n : ℕ) : GL2 n ≃ GL2 n where
  toFun g := ⟨(g.1ᵀ)⁻¹, gl2_det_transpose_inv g⟩
  invFun g := ⟨(g.1ᵀ)⁻¹, gl2_det_transpose_inv g⟩
  left_inv g := by
    apply Subtype.ext
    have h1 : g.1ᵀ * (g.1ᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv g.1ᵀ (by rw [Matrix.det_transpose]; exact gl2_isUnit_det g)
    have h2 : ((g.1ᵀ)⁻¹)ᵀ * g.1 = 1 := by
      calc ((g.1ᵀ)⁻¹)ᵀ * g.1 = ((g.1ᵀ)⁻¹)ᵀ * (g.1ᵀ)ᵀ := by rw [Matrix.transpose_transpose]
        _ = (g.1ᵀ * (g.1ᵀ)⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ := by rw [h1]
        _ = 1 := Matrix.transpose_one
    have h3 : ((g.1ᵀ)⁻¹)ᵀ * (((g.1ᵀ)⁻¹)ᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv ((g.1ᵀ)⁻¹)ᵀ (by rw [Matrix.det_transpose, gl2_det_transpose_inv]; exact isUnit_one)
    calc (((g.1ᵀ)⁻¹)ᵀ)⁻¹ = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) * (((g.1ᵀ)⁻¹)ᵀ)⁻¹ := (Matrix.one_mul _).symm
      _ = (g.1 * ((g.1ᵀ)⁻¹)ᵀ) * (((g.1ᵀ)⁻¹)ᵀ)⁻¹ := by
          have h2' : g.1 * ((g.1ᵀ)⁻¹)ᵀ = 1 := by
            have hinv : (g.1ᵀ)⁻¹ * g.1ᵀ = 1 :=
              Matrix.nonsing_inv_mul g.1ᵀ (by rw [Matrix.det_transpose]; exact gl2_isUnit_det g)
            calc g.1 * ((g.1ᵀ)⁻¹)ᵀ = (g.1ᵀ)ᵀ * ((g.1ᵀ)⁻¹)ᵀ := by rw [Matrix.transpose_transpose]
              _ = ((g.1ᵀ)⁻¹ * g.1ᵀ)ᵀ := (Matrix.transpose_mul _ _).symm
              _ = (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ := by rw [hinv]
              _ = 1 := Matrix.transpose_one
          rw [h2']
      _ = g.1 * (((g.1ᵀ)⁻¹)ᵀ * (((g.1ᵀ)⁻¹)ᵀ)⁻¹) := Matrix.mul_assoc _ _ _
      _ = g.1 := by rw [h3, Matrix.mul_one]
  right_inv g := by
    apply Subtype.ext
    have h1 : g.1ᵀ * (g.1ᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv g.1ᵀ (by rw [Matrix.det_transpose]; exact gl2_isUnit_det g)
    have h3 : ((g.1ᵀ)⁻¹)ᵀ * (((g.1ᵀ)⁻¹)ᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv ((g.1ᵀ)⁻¹)ᵀ (by rw [Matrix.det_transpose, gl2_det_transpose_inv]; exact isUnit_one)
    have h2' : g.1 * ((g.1ᵀ)⁻¹)ᵀ = 1 := by
      have hinv : (g.1ᵀ)⁻¹ * g.1ᵀ = 1 :=
        Matrix.nonsing_inv_mul g.1ᵀ (by rw [Matrix.det_transpose]; exact gl2_isUnit_det g)
      calc g.1 * ((g.1ᵀ)⁻¹)ᵀ = (g.1ᵀ)ᵀ * ((g.1ᵀ)⁻¹)ᵀ := by rw [Matrix.transpose_transpose]
        _ = ((g.1ᵀ)⁻¹ * g.1ᵀ)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ := by rw [hinv]
        _ = 1 := Matrix.transpose_one
    calc (((g.1ᵀ)⁻¹)ᵀ)⁻¹ = 1 * (((g.1ᵀ)⁻¹)ᵀ)⁻¹ := (Matrix.one_mul _).symm
      _ = (g.1 * ((g.1ᵀ)⁻¹)ᵀ) * (((g.1ᵀ)⁻¹)ᵀ)⁻¹ := by rw [h2']
      _ = g.1 * (((g.1ᵀ)⁻¹)ᵀ * (((g.1ᵀ)⁻¹)ᵀ)⁻¹) := Matrix.mul_assoc _ _ _
      _ = g.1 := by rw [h3, Matrix.mul_one]

/-- Column `i` of `g` is orthogonal to column `j` of `(gᵀ)⁻¹` whenever `i ≠ j`. -/
lemma gl2_col_dot_dual_eq_zero {n : ℕ} (g : GL2 n) {i j : Fin n} (hij : i ≠ j) :
    dotProduct (fun r => g.1 r i) (fun r => (gl2DualEquiv n g).1 r j) = 0 := by
  have hmul : g.1ᵀ * (g.1ᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv g.1ᵀ (by rw [Matrix.det_transpose]; exact gl2_isUnit_det g)
  have hent := congrFun (congrFun hmul i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, gl2DualEquiv,
    Matrix.one_apply, hij] using hent

/-- Column permutation bijection on `GL2 n` (determinant is invariant since `-1 = 1` in `𝔽₂`). -/
def gl2PermColsEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL2 n ≃ GL2 n where
  toFun g := ⟨g.1.submatrix id σ, by
    have hsign : ∀ s : ℤˣ, ((s : ℤ) : ZMod 2) = 1 := fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> decide
    rw [← Matrix.det_transpose]
    have htr : (g.1.submatrix id σ)ᵀ = g.1ᵀ.submatrix σ id := by ext i j; rfl
    rw [htr, Matrix.det_permute, hsign, one_mul, Matrix.det_transpose, g.2]⟩
  invFun g := ⟨g.1.submatrix id σ.symm, by
    have hsign : ∀ s : ℤˣ, ((s : ℤ) : ZMod 2) = 1 := fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> decide
    rw [← Matrix.det_transpose]
    have htr : (g.1.submatrix id σ.symm)ᵀ = g.1ᵀ.submatrix σ.symm id := by ext i j; rfl
    rw [htr, Matrix.det_permute, hsign, one_mul, Matrix.det_transpose, g.2]⟩
  left_inv g := by apply Subtype.ext; ext i j; simp [Matrix.submatrix]
  right_inv g := by apply Subtype.ext; ext i j; simp [Matrix.submatrix]

lemma gl2_det_eq_one_iff_linearIndependent_cols {n : ℕ} (g : Matrix (Fin n) (Fin n) (ZMod 2)) :
    g.det = 1 ↔ LinearIndependent (ZMod 2) (fun j : Fin n => fun r : Fin n => g r j) := by
  have hker_iff : LinearIndependent (ZMod 2) (fun j : Fin n => fun r : Fin n => g r j) ↔
      LinearMap.ker g.mulVecLin = ⊥ := by
    rw [Fintype.linearIndependent_iff, Submodule.eq_bot_iff]
    constructor
    · intro hli v hv
      rw [LinearMap.mem_ker] at hv
      have hsum : ∑ j : Fin n, v j • (fun r => g r j) = 0 := by
        funext r
        have hr := congrFun hv r
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
      funext j; exact hli v hsum j
    · intro hker v hv j
      have hvker : v ∈ LinearMap.ker g.mulVecLin := by
        rw [LinearMap.mem_ker]
        funext r
        have hr := congrFun hv r
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
      exact congrFun (hker v hvker) j
  rw [hker_iff]
  constructor
  · intro hdet
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (by rw [hdet]; exact isUnit_one)
    calc v = (1 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v := (Matrix.one_mulVec v).symm
      _ = (g⁻¹ * g).mulVec v := by rw [hinv]
      _ = g⁻¹.mulVec (g.mulVec v) := (Matrix.mulVec_mulVec v g⁻¹ g).symm
      _ = 0 := by rw [show g.mulVec v = 0 from hv, Matrix.mulVec_zero]
  · intro hker
    have hinj : Function.Injective g.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective g.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    choose colB hcolB using fun j : Fin n => hsurj (Pi.single j (1 : ZMod 2))
    let B : Matrix (Fin n) (Fin n) (ZMod 2) := fun r j => colB j r
    have hgB : g * B = 1 := by
      ext i j
      have h1 : (g * B) i j = g.mulVecLin (colB j) i := by rw [Matrix.mul_apply]; rfl
      rw [h1, hcolB j]; simp [Matrix.one_apply, Pi.single_apply]
    have hBTgT : Bᵀ * gᵀ = 1 := by
      rw [← Matrix.transpose_mul, hgB, Matrix.transpose_one]
    have hne : gᵀ.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hBTgT
    rw [Matrix.det_transpose] at hne
    exact zmod2_eq_one_of_ne_zero hne

/-- Linear independence of `Fin.snoc v w` over `𝔽₂`. -/
lemma linearIndependent_snoc_iff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {k : ℕ} (v : Fin k → E) (w : E) :
    LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => E) v w) ↔
      LinearIndependent (ZMod 2) v ∧ w ∉ Submodule.span (ZMod 2) (Set.range v) := by
  constructor
  · intro hli
    constructor
    · have hcomp := hli.comp Fin.castSucc (Fin.castSucc_injective k)
      simpa [Function.comp_def, Fin.snoc_castSucc] using hcomp
    · intro hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      rcases hw with ⟨c, hc⟩
      have h0 : ∑ i : Fin (k + 1),
          Fin.snoc (α := fun _ => ZMod 2) c (1 : ZMod 2) i • Fin.snoc (α := fun _ => E) v w i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
        rw [hc, zmod2_vec_add_self]
      have hlast := Fintype.linearIndependent_iff.mp hli (Fin.snoc (α := fun _ => ZMod 2) c 1) h0 (Fin.last k)
      rw [Fin.snoc_last] at hlast
      exact absurd hlast (by decide)
  · rintro ⟨hli, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      have h1 : c (Fin.last k) = 1 := zmod2_eq_one_of_ne_zero hne
      rw [h1, one_smul] at hc
      have hweq : w = ∑ i : Fin k, c i.castSucc • v i := by
        calc w = 0 + w := (zero_add w).symm
          _ = ((∑ i : Fin k, c i.castSucc • v i) + (∑ i : Fin k, c i.castSucc • v i)) + w := by
                rw [zmod2_vec_add_self]
          _ = (∑ i : Fin k, c i.castSucc • v i) + ((∑ i : Fin k, c i.castSucc • v i) + w) := add_assoc _ _ _
          _ = ∑ i : Fin k, c i.castSucc • v i := by rw [hc, add_zero]
      apply hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun i => c i.castSucc, hweq.symm⟩
    rw [hlast, zero_smul, add_zero] at hc
    have hprev := Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hc
    intro i
    refine Fin.lastCases hlast hprev i

open Classical in
/-- Exact number of linearly independent `m`-tuples in `𝔽₂^n` whose first `min m a` entries
lie inside a fixed subspace `K ≤ 𝔽₂^n` of dimension `d`. -/
lemma card_linIndep_prefix_in_subspace {n : ℕ}
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : ℕ) :
    ∀ m : ℕ,
      Fintype.card { v : Fin m → (Fin n → ZMod 2) //
        LinearIndependent (ZMod 2) v ∧ ∀ i : Fin m, i.1 < a → v i ∈ K } =
      ∏ j : Fin m, (2 ^ (if j.1 < a then Module.finrank (ZMod 2) K else n) - 2 ^ j.1) := by
  intro m
  induction m with
  | zero =>
      have huniq : Unique { v : Fin 0 → (Fin n → ZMod 2) //
          LinearIndependent (ZMod 2) v ∧ ∀ i : Fin 0, i.1 < a → v i ∈ K } :=
        { default := ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
          uniq := fun ⟨v, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
      simp [Fintype.card_unique]
  | succ m ih =>
      let Tprev := { v : Fin m → (Fin n → ZMod 2) //
        LinearIndependent (ZMod 2) v ∧ ∀ i : Fin m, i.1 < a → v i ∈ K }
      let Tcurr := { v : Fin (m + 1) → (Fin n → ZMod 2) //
        LinearIndependent (ZMod 2) v ∧ ∀ i : Fin (m + 1), i.1 < a → v i ∈ K }
      let Amb : Submodule (ZMod 2) (Fin n → ZMod 2) := if m < a then K else ⊤
      have snoc_self : ∀ f : Fin (m + 1) → (Fin n → ZMod 2),
          Fin.snoc (α := fun _ => Fin n → ZMod 2) (fun i => f i.castSucc) (f (Fin.last m)) = f := fun f => by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp
      let proj : Tcurr → Tprev := fun v =>
        ⟨fun i => v.1 i.castSucc,
         ((linearIndependent_snoc_iff (fun i => v.1 i.castSucc) (v.1 (Fin.last m))).mp
           (by rw [snoc_self]; exact v.2.1)).1,
         fun i hi => v.2.2 i.castSucc hi⟩
      have hcard_sum : Fintype.card Tcurr =
          ∑ v : Tprev, (Finset.univ.filter fun u : Tcurr => proj u = v).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj) (fun _ _ => Finset.mem_univ _)]
      have hfiber : ∀ v : Tprev,
          (Finset.univ.filter fun u : Tcurr => proj u = v).card =
            2 ^ (if m < a then Module.finrank (ZMod 2) K else n) - 2 ^ m := by
        intro v
        let S : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v.1)
        have hS_le : S ≤ Amb := by
          by_cases hma : m < a
          · simp only [Amb, hma, ↓reduceIte, S]
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact v.2.2 i (lt_trans i.isLt hma)
          · simp only [Amb, hma, ↓reduceIte]; exact le_top
        have hS_dim : Module.finrank (ZMod 2) S = m := by
          rw [finrank_span_eq_card v.2.1, Fintype.card_fin]
        have hS_card : (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ S).card = 2 ^ m := by
          have h1 : (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ S).card = Fintype.card S := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1]
          have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
          simpa [Nat.card_eq_fintype_card, ZMod.card, hS_dim] using h2
        have hAmb_card : (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ Amb).card =
            2 ^ (if m < a then Module.finrank (ZMod 2) K else n) := by
          have h1 : (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ Amb).card = Fintype.card Amb := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1]
          have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Amb)
          have hdim : Module.finrank (ZMod 2) Amb = if m < a then Module.finrank (ZMod 2) K else n := by
            by_cases hma : m < a
            · have hAmb : Amb = K := by simp [Amb, hma]
              rw [hAmb]; simp [hma]
            · have hAmb : Amb = ⊤ := by simp [Amb, hma]
              rw [hAmb, finrank_top, Module.finrank_fin_fun]; simp [hma]
          simpa [Nat.card_eq_fintype_card, ZMod.card, hdim] using h2
        let Wset := (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ Amb) \
            (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ S)
        have hfib_eq : (Finset.univ.filter fun u : Tcurr => proj u = v).card = Wset.card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun u => ⟨u.1.1 (Fin.last m), by
                have hproj : proj u.1 = v := (Finset.mem_filter.mp u.2).2
                have hv_eq : (fun i : Fin m => u.1.1 i.castSucc) = v.1 := congrArg Subtype.val hproj
                have hsnoc : Fin.snoc (α := fun _ => Fin n → ZMod 2) v.1 (u.1.1 (Fin.last m)) = u.1.1 := by
                  rw [← hv_eq]; exact snoc_self u.1.1
                have hli : LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin n → ZMod 2) v.1 (u.1.1 (Fin.last m))) := by
                  rw [hsnoc]; exact u.1.2.1
                have hnotS := ((linearIndependent_snoc_iff v.1 _).mp hli).2
                have hmemAmb : u.1.1 (Fin.last m) ∈ Amb := by
                  by_cases hma : m < a
                  · simp only [Amb, hma, ↓reduceIte]; exact u.1.2.2 (Fin.last m) hma
                  · simp only [Amb, hma, ↓reduceIte]; exact Submodule.mem_top
                exact Finset.mem_sdiff.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemAmb⟩,
                   fun hm => hnotS (Finset.mem_filter.mp hm).2⟩⟩
              invFun := fun w =>
                ⟨⟨Fin.snoc (α := fun _ => Fin n → ZMod 2) v.1 w.1,
                  (linearIndependent_snoc_iff v.1 w.1).mpr
                    ⟨v.2.1, fun hm => (Finset.mem_sdiff.mp w.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩,
                  fun i => by
                    refine Fin.lastCases ?_ ?_ i
                    · intro hm
                      have hmemAmb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w.2).1).2
                      simp only [Fin.snoc_last]
                      have hma : m < a := by simpa using hm
                      simpa [Amb, hma] using hmemAmb
                    · intro j hj
                      simp only [Fin.snoc_castSucc]
                      exact v.2.2 j hj⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun j => by simp [proj])⟩⟩
              left_inv := fun u => by
                apply Subtype.ext; apply Subtype.ext
                change Fin.snoc (α := fun _ => Fin n → ZMod 2) v.1 (u.1.1 (Fin.last m)) = u.1.1
                have hproj : proj u.1 = v := (Finset.mem_filter.mp u.2).2
                have hv_eq : (fun i : Fin m => u.1.1 i.castSucc) = v.1 := congrArg Subtype.val hproj
                rw [← hv_eq]; exact snoc_self u.1.1
              right_inv := fun w => Subtype.ext (by simp) }
        rw [hfib_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (by
          intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_le (Finset.mem_filter.mp hw).2⟩),
          hAmb_card, hS_card]
      rw [hcard_sum, Finset.sum_congr rfl fun v _ => hfiber v, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, ih, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]

open Classical in
/-- **Core `GL_n(𝔽₂)` Counting Lemma (Zero Real Numbers, Zero Division):**
For ANY subspace `K ≤ 𝔽₂^n` of dimension `d = finrank K` and ANY `a ≤ n`, the number of
`g ∈ GL2 n` whose first `a` columns all lie in `K` satisfies:
`card { g ∈ GL2 n | ∀ i < a, col_i(g) ∈ K } * 2^(a * (n - d)) ≤ card (GL2 n)`. -/
lemma gl2_first_cols_in_subspace_card_le {n a : ℕ} (ha : a ≤ n)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Finset.univ.filter fun g : GL2 n =>
      ∀ i : Fin a, (fun r => g.1 r ⟨i.1, lt_of_lt_of_le i.isLt ha⟩) ∈ K).card *
      2 ^ (a * (n - Module.finrank (ZMod 2) K)) ≤ Fintype.card (GL2 n) := by
  let eGL : GL2 n ≃ { v : Fin n → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) v } :=
    { toFun := fun g => ⟨fun j r => g.1 r j, (gl2_det_eq_one_iff_linearIndependent_cols g.1).mp g.2⟩
      invFun := fun v => ⟨Matrix.of fun r j => v.1 j r,
        (gl2_det_eq_one_iff_linearIndependent_cols _).mpr v.2⟩
      left_inv := fun g => Subtype.ext (by ext r j; rfl)
      right_inv := fun v => Subtype.ext (by funext j r; rfl) }
  have hGL_card : Fintype.card (GL2 n) = ∏ j : Fin n, (2 ^ n - 2 ^ j.1) := by
    rw [Fintype.card_congr eGL]
    have h0 := card_linIndep_prefix_in_subspace (n := n) K 0 n
    have heq : Fintype.card { v : Fin n → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) v } =
        Fintype.card { v : Fin n → (Fin n → ZMod 2) //
          LinearIndependent (ZMod 2) v ∧ ∀ i : Fin n, i.1 < 0 → v i ∈ K } :=
      Fintype.card_congr
        { toFun := fun v => ⟨v.1, v.2, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
          invFun := fun v => ⟨v.1, v.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, h0]
    refine Finset.prod_congr rfl fun j _ => by simp
  have hGood_card : (Finset.univ.filter fun g : GL2 n =>
      ∀ i : Fin a, (fun r => g.1 r ⟨i.1, lt_of_lt_of_le i.isLt ha⟩) ∈ K).card =
      ∏ j : Fin n, (2 ^ (if j.1 < a then Module.finrank (ZMod 2) K else n) - 2 ^ j.1) := by
    rw [← Fintype.card_coe]
    have heq : Fintype.card ↥(Finset.univ.filter fun g : GL2 n =>
        ∀ i : Fin a, (fun r => g.1 r ⟨i.1, lt_of_lt_of_le i.isLt ha⟩) ∈ K) =
        Fintype.card { v : Fin n → (Fin n → ZMod 2) //
          LinearIndependent (ZMod 2) v ∧ ∀ i : Fin n, i.1 < a → v i ∈ K } :=
      Fintype.card_congr
        { toFun := fun g => ⟨(eGL g.1).1, (eGL g.1).2, fun i hi =>
            (Finset.mem_filter.mp g.2).2 ⟨i.1, hi⟩⟩
          invFun := fun v => ⟨eGL.symm ⟨v.1, v.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => v.2.2 ⟨i.1, lt_of_lt_of_le i.isLt ha⟩ i.isLt⟩⟩
          left_inv := fun g => Subtype.ext (eGL.symm_apply_apply g.1)
          right_inv := fun v => Subtype.ext (by
            change (eGL (eGL.symm ⟨v.1, v.2.1⟩)).1 = v.1
            rw [eGL.apply_symm_apply]) }
    rw [heq, card_linIndep_prefix_in_subspace K a n]
  rw [hGood_card, hGL_card]
  set d := Module.finrank (ZMod 2) K
  have hd_le : d ≤ n := by
    have := Submodule.finrank_le K; simpa [Module.finrank_fin_fun] using this
  have hpow_prod : 2 ^ (a * (n - d)) =
      ∏ j : Fin n, (if j.1 < a then 2 ^ (n - d) else 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j : Fin n => j.1 < a)]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < a),
        if j.1 < a then 2 ^ (n - d) else 1) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n => j.1 < a), 2 ^ (n - d) :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < a),
        if j.1 < a then 2 ^ (n - d) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter fun j : Fin n => j.1 < a).card = a := by
      have heq : (Finset.univ.filter fun j : Fin n => j.1 < a) =
          Finset.univ.image (fun i : Fin a => (⟨i.1, lt_of_lt_of_le i.isLt ha⟩ : Fin n)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [heq, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_univ, Fintype.card_fin]
    rw [hcard, ← pow_mul, mul_comm]
  rw [hpow_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  by_cases hj : j.1 < a
  · simp only [hj, ↓reduceIte]
    by_cases hjd : j.1 ≤ d
    · have hpow_le : 2 ^ j.1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hjd
      rw [Nat.sub_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le hd_le]
      exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) (2 ^ n)
    · have h0 : 2 ^ d - 2 ^ j.1 = 0 :=
        Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [h0, zero_mul]; exact Nat.zero_le _
  · simp only [hj, ↓reduceIte, mul_one]; exact le_rfl

open Classical in
/-- Column-shifted version of `gl2_first_cols_in_subspace_card_le` for dual orthogonal block
`g ↦ (gᵀ)⁻¹` on columns `[off, off + a₂)`. -/
lemma gl2_dual_shifted_cols_in_subspace_card_le {n off a : ℕ} (ha : off + a ≤ n)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Finset.univ.filter fun g : GL2 n =>
      ∀ i : Fin a, (fun r => (gl2DualEquiv n g).1 r ⟨off + i.1, by omega⟩) ∈ K).card *
      2 ^ (a * (n - Module.finrank (ZMod 2) K)) ≤ Fintype.card (GL2 n) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, pow_zero, mul_one]
    exact Finset.card_filter_le _ _
  · have hn_pos : 0 < n := by omega
    have hoff_lt : off < n := by omega
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun k => ⟨(k.1 + off) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun k => ⟨(k.1 + (n - off)) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun k => Fin.ext (by
          dsimp only
          have hmod : (k.1 + off) % n + (n - off) ≡ k.1 + off + (n - off) [MOD n] :=
            (Nat.mod_modEq _ _).add_right _
          rw [Nat.ModEq] at hmod
          have h2 : k.1 + off + (n - off) = k.1 + n := by omega
          rw [hmod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
        right_inv := fun k => Fin.ext (by
          dsimp only
          have hmod : (k.1 + (n - off)) % n + off ≡ k.1 + (n - off) + off [MOD n] :=
            (Nat.mod_modEq _ _).add_right _
          rw [Nat.ModEq] at hmod
          have h2 : k.1 + (n - off) + off = k.1 + n := by omega
          rw [hmod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
    let eTot : GL2 n ≃ GL2 n := (gl2DualEquiv n).trans (gl2PermColsEquiv σ)
    have hσ_apply : ∀ i : Fin a, σ ⟨i.1, by omega⟩ = ⟨off + i.1, by omega⟩ := fun i => by
      apply Fin.ext
      change (i.1 + off) % n = off + i.1
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    have hcard_eq : (Finset.univ.filter fun g : GL2 n =>
        ∀ i : Fin a, (fun r => (gl2DualEquiv n g).1 r ⟨off + i.1, by omega⟩) ∈ K).card =
        (Finset.univ.filter fun g : GL2 n =>
          ∀ i : Fin a, (fun r => g.1 r ⟨i.1, by omega⟩) ∈ K).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨eTot x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
            have h1 := (Finset.mem_filter.mp x.2).2 i
            have hcol : (fun r => (eTot x.1).1 r ⟨i.1, by omega⟩) =
                (fun r => (gl2DualEquiv n x.1).1 r ⟨off + i.1, by omega⟩) := by
              funext r; change (gl2DualEquiv n x.1).1 r (σ ⟨i.1, by omega⟩) = _; rw [hσ_apply i]
            rwa [hcol]⟩⟩
          invFun := fun y => ⟨eTot.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
            have h1 := (Finset.mem_filter.mp y.2).2 i
            have h2 := congrArg (fun g : GL2 n => g.1) (eTot.apply_symm_apply y.1)
            have hcol : (fun r => (gl2DualEquiv n (eTot.symm y.1)).1 r ⟨off + i.1, by omega⟩) =
                (fun r => y.1.1 r ⟨i.1, by omega⟩) := by
              funext r
              have hr := congrFun (congrFun h2 r) ⟨i.1, by omega⟩
              change (gl2DualEquiv n (eTot.symm y.1)).1 r (σ ⟨i.1, by omega⟩) = y.1.1 r ⟨i.1, by omega⟩ at hr
              rwa [hσ_apply i] at hr
            rwa [hcol]⟩⟩
          left_inv := fun x => Subtype.ext (eTot.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eTot.apply_symm_apply y.1) }
    rw [hcard_eq]
    exact gl2_first_cols_in_subspace_card_le (by omega) K

/-! ### 2.2 Simultaneous Orthogonal-Pair Double-Counting (`V₁ ⊥ V_{B1}`) -/

lemma mem_matPerp_dataSubspace_iff {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M ∈ matPerp (dataSubspace V) ↔ ∀ v ∈ V, M.mulVec v = 0 := by
  constructor
  · intro hM v hv
    funext i
    let C : Matrix (Fin n) (Fin n) (ZMod 2) :=
      Matrix.of fun r c => Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) r * v c
    have hC : C ∈ dataSubspace V := by
      intro r
      by_cases hri : r = i
      · subst hri
        have heq : C r = v := by funext c; simp [C]
        rwa [heq]
      · have hz : C r = 0 := by funext c; simp [C, Pi.single_eq_of_ne hri]
        rw [hz]; exact V.zero_mem
    have hdot := hM C hC
    rw [matDot_comm, matDot_outer] at hdot
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm] using hdot
  · intro hM C hC
    unfold matDot
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun (hM (C i) (hC i)) i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← hi]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Simultaneous Orthogonal-Pair Rank-Drop Double-Counting (Pure `Nat` Over `𝔽₂`):**
Given two matrix subspaces `HA, HBT ≤ 𝔽₂^{n×n}` and parameters `(a1A, a2A, bA)`, `(a1B, a2B, bB)`
with `a2A + a2B ≤ n`, `dim HA = 0 ∨ dim HA + 1 ≤ (a1A + a2A) * (bA + 1)`, and
`dim HBT = 0 ∨ dim HBT + 1 ≤ (a1B + a2B) * (bB + 1)`:
there exist `U1A, V1A, U1B, V1B ≤ 𝔽₂^n` with `dim U1A ≤ a1A`, `dim V1A ≤ a2A`, `dim U1B ≤ a1B`,
`dim V1B ≤ a2B`, and **`V1A ⊥ V1B`** (`V1B ≤ vecPerp V1A`), such that:
- every `M ∈ HA` with `Mᵀ U1A = 0` and `M V1A = 0` has `rank M ≤ bA`, AND
- every `N ∈ HBT` with `Nᵀ U1B = 0` and `N V1B = 0` has `rank N ≤ bB`. -/
theorem stepB_simultaneous_orth_pair_rank_drop {n a1A a2A bA a1B a2B bB : ℕ}
    (HA HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (ha2 : a2A + a2B ≤ n)
    (hA_cond : Module.finrank (ZMod 2) HA = 0 ∨
      Module.finrank (ZMod 2) HA + 1 ≤ (a1A + a2A) * (bA + 1))
    (hB_cond : Module.finrank (ZMod 2) HBT = 0 ∨
      Module.finrank (ZMod 2) HBT + 1 ≤ (a1B + a2B) * (bB + 1)) :
    ∃ (U1A V1A U1B V1B : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) U1A ≤ a1A ∧
      Module.finrank (ZMod 2) V1A ≤ a2A ∧
      Module.finrank (ZMod 2) U1B ≤ a1B ∧
      Module.finrank (ZMod 2) V1B ≤ a2B ∧
      (∀ v ∈ V1A, ∀ w ∈ V1B, dotProduct v w = 0) ∧
      (∀ M ∈ HA, (∀ u ∈ U1A, Mᵀ.mulVec u = 0) → (∀ v ∈ V1A, M.mulVec v = 0) → Matrix.rank M ≤ bA) ∧
      (∀ N ∈ HBT, (∀ u ∈ U1B, Nᵀ.mulVec u = 0) → (∀ v ∈ V1B, N.mulVec v = 0) → Matrix.rank N ≤ bB) := by
  classical
  let Ω := GL2 n × (Fin a1A → Fin n → ZMod 2) × (Fin a1B → Fin n → ZMod 2)
  have hGL_pos : 0 < Fintype.card (GL2 n) :=
    Fintype.card_pos_iff.mpr ⟨⟨1, Matrix.det_one⟩⟩
  have hΩ_card : Fintype.card Ω = Fintype.card (GL2 n) * 2 ^ (a1A * n) * 2 ^ (a1B * n) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    rw [mul_comm n a1A, mul_comm n a1B]; ring
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hΩ_card]; positivity
  let BadA : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    Finset.univ.filter fun M => M ∈ HA ∧ bA + 1 ≤ Matrix.rank M
  let BadB : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    Finset.univ.filter fun N => N ∈ HBT ∧ bB + 1 ≤ Matrix.rank N
  let hitA : Ω → Matrix (Fin n) (Fin n) (ZMod 2) → Prop := fun ω M =>
    (∀ i : Fin a1A, Mᵀ.mulVec (ω.2.1 i) = 0) ∧
    (∀ j : Fin a2A, M.mulVec (fun r => ω.1.1 r ⟨j.1, by omega⟩) = 0)
  let hitB : Ω → Matrix (Fin n) (Fin n) (ZMod 2) → Prop := fun ω N =>
    (∀ i : Fin a1B, Nᵀ.mulVec (ω.2.2 i) = 0) ∧
    (∀ j : Fin a2B, N.mulVec (fun r => (gl2DualEquiv n ω.1).1 r ⟨a2A + j.1, by omega⟩) = 0)
  let cntA : Ω → ℕ := fun ω => (BadA.filter fun M => hitA ω M).card
  let cntB : Ω → ℕ := fun ω => (BadB.filter fun N => hitB ω N).card
  -- Helper: fiber bound for a single matrix M of rank ≥ b + 1 on U-part
  have hU_fiber : ∀ (a1 : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      (Finset.univ.filter fun u : Fin a1 → Fin n → ZMod 2 =>
        ∀ i : Fin a1, Mᵀ.mulVec (u i) = 0).card * 2 ^ (a1 * Matrix.rank M) = 2 ^ (a1 * n) := by
    intro a1 M
    have heq : (Finset.univ.filter fun u : Fin a1 → Fin n → ZMod 2 =>
        ∀ i : Fin a1, Mᵀ.mulVec (u i) = 0).card =
        Fintype.card (Fin a1 → LinearMap.ker Mᵀ.mulVecLin) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun u i => ⟨u.1 i, LinearMap.mem_ker.mpr ((Finset.mem_filter.mp u.2).2 i)⟩
          invFun := fun f => ⟨fun i => (f i).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i => LinearMap.mem_ker.mp (f i).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_fun, Fintype.card_fin]
    have hker_card : Fintype.card (LinearMap.ker Mᵀ.mulVecLin) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Mᵀ.mulVecLin)
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) + Matrix.rank M = n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hrkT : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = Matrix.rank M := by
        change Matrix.rank Mᵀ = Matrix.rank M; exact Matrix.rank_transpose M
      rw [hrkT] at hrn; omega
    rw [hker_card, ← pow_mul, mul_comm _ a1, ← pow_add, ← mul_add, hker_dim]
  -- Bound 2 * ∑ ω, cntA ω < |Ω|
  have hsumA_lt : 2 * (∑ ω : Ω, cntA ω) < Fintype.card Ω := by
    have hswap : ∑ ω : Ω, cntA ω =
        ∑ M ∈ BadA, (Finset.univ.filter fun ω : Ω => hitA ω M).card := by
      simp only [cntA, Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap]
    rcases hA_cond with hA0 | hAle
    · have hEmpty : BadA = ∅ := by
        ext M; simp only [BadA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hM, hrk⟩
        have hbot : HA = ⊥ := Submodule.finrank_eq_zero.mp hA0
        rw [hbot, Submodule.mem_bot] at hM; rw [hM, Matrix.rank_zero] at hrk; omega
      rw [hEmpty, Finset.sum_empty, mul_zero]; exact hΩ_pos
    · have hfiberA : ∀ M ∈ BadA,
          (Finset.univ.filter fun ω : Ω => hitA ω M).card * 2 ^ ((a1A + a2A) * (bA + 1)) ≤
            Fintype.card Ω := by
        intro M hM
        have hMrk : bA + 1 ≤ Matrix.rank M := (Finset.mem_filter.mp hM).2.2
        have hprod_card : (Finset.univ.filter fun ω : Ω => hitA ω M).card =
            (Finset.univ.filter fun g : GL2 n =>
              ∀ j : Fin a2A, (fun r => g.1 r ⟨j.1, by omega⟩) ∈ LinearMap.ker M.mulVecLin).card *
            (Finset.univ.filter fun u : Fin a1A → Fin n → ZMod 2 =>
              ∀ i : Fin a1A, Mᵀ.mulVec (u i) = 0).card *
            2 ^ (a1B * n) := by
          rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe]
          have hcB : 2 ^ (a1B * n) = Fintype.card (Fin a1B → Fin n → ZMod 2) := by
            simp [ZMod.card, ← pow_mul, mul_comm]
          rw [hcB, ← Fintype.card_prod, ← Fintype.card_prod]
          exact Fintype.card_congr
            { toFun := fun ⟨⟨g, u1, u2⟩, h⟩ =>
                let h' := (Finset.mem_filter.mp h).2
                ((⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => LinearMap.mem_ker.mpr (h'.2 j)⟩⟩,
                  ⟨u1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1⟩⟩), u2)
              invFun := fun ⟨⟨⟨g, hg⟩, ⟨u1, hu1⟩⟩, u2⟩ =>
                ⟨(g, u1, u2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨(Finset.mem_filter.mp hu1).2,
                   fun j => LinearMap.mem_ker.mp ((Finset.mem_filter.mp hg).2 j)⟩⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hker_dim : n - Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = Matrix.rank M := by
          have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
          rw [Module.finrank_fin_fun] at hrn
          have hrk_eq : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = Matrix.rank M := rfl
          omega
        have hGL_le := gl2_first_cols_in_subspace_card_le (a := a2A) (by omega) (LinearMap.ker M.mulVecLin)
        rw [hker_dim] at hGL_le
        have hU_eq := hU_fiber a1A M
        have hpow_le : 2 ^ ((a1A + a2A) * (bA + 1)) ≤ 2 ^ (a2A * Matrix.rank M) * 2 ^ (a1A * Matrix.rank M) := by
          rw [← pow_add, ← add_mul, add_comm a2A a1A]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hMrk)
        rw [hprod_card, hΩ_card]
        calc _ ≤ ((Finset.univ.filter fun g : GL2 n =>
                ∀ j : Fin a2A, (fun r => g.1 r ⟨j.1, by omega⟩) ∈ LinearMap.ker M.mulVecLin).card *
              (Finset.univ.filter fun u : Fin a1A → Fin n → ZMod 2 =>
                ∀ i : Fin a1A, Mᵀ.mulVec (u i) = 0).card * 2 ^ (a1B * n)) *
              (2 ^ (a2A * Matrix.rank M) * 2 ^ (a1A * Matrix.rank M)) := Nat.mul_le_mul_left _ hpow_le
          _ = ((Finset.univ.filter fun g : GL2 n =>
                ∀ j : Fin a2A, (fun r => g.1 r ⟨j.1, by omega⟩) ∈ LinearMap.ker M.mulVecLin).card *
                2 ^ (a2A * Matrix.rank M)) *
              ((Finset.univ.filter fun u : Fin a1A → Fin n → ZMod 2 =>
                ∀ i : Fin a1A, Mᵀ.mulVec (u i) = 0).card * 2 ^ (a1A * Matrix.rank M)) *
              2 ^ (a1B * n) := by ring
          _ ≤ Fintype.card (GL2 n) * 2 ^ (a1A * n) * 2 ^ (a1B * n) := by
              rw [hU_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hGL_le)
      -- Since 0 ∉ BadA, BadA.card < 2^(finrank HA), so 2 * BadA.card < 2^((a1A + a2A)*(bA + 1))!
      have hBadA_lt : BadA.card < 2 ^ Module.finrank (ZMod 2) HA := by
        have h0_not : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∉ BadA := by
          simp [BadA, Matrix.rank_zero]
        have hsub : BadA ⊂ Finset.univ.filter (· ∈ HA) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun M hM =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2.1⟩, fun heq => ?_⟩
          have h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∈ Finset.univ.filter (· ∈ HA) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, HA.zero_mem⟩
          rw [← heq] at h0; exact h0_not h0
        have hcard_HA : (Finset.univ.filter (· ∈ HA)).card = 2 ^ Module.finrank (ZMod 2) HA := by
          have h1 : (Finset.univ.filter (· ∈ HA)).card = Fintype.card HA := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1]
          simpa [Nat.card_eq_fintype_card, ZMod.card] using
            Module.card_eq_pow_finrank (K := ZMod 2) (V := HA)
        rw [← hcard_HA]
        exact Finset.card_lt_card hsub
      have h2Bad : 2 * BadA.card < 2 ^ ((a1A + a2A) * (bA + 1)) := by
        calc 2 * BadA.card < 2 * 2 ^ Module.finrank (ZMod 2) HA := Nat.mul_lt_mul_of_pos_left hBadA_lt (by norm_num)
          _ = 2 ^ (Module.finrank (ZMod 2) HA + 1) := by rw [pow_succ']
          _ ≤ 2 ^ ((a1A + a2A) * (bA + 1)) := Nat.pow_le_pow_right (by norm_num) hAle
      have hmul_lt : 2 * (∑ M ∈ BadA, (Finset.univ.filter fun ω : Ω => hitA ω M).card) *
          2 ^ ((a1A + a2A) * (bA + 1)) < Fintype.card Ω * 2 ^ ((a1A + a2A) * (bA + 1)) := by
        calc 2 * (∑ M ∈ BadA, (Finset.univ.filter fun ω : Ω => hitA ω M).card) *
              2 ^ ((a1A + a2A) * (bA + 1))
            = 2 * ∑ M ∈ BadA, ((Finset.univ.filter fun ω : Ω => hitA ω M).card *
                2 ^ ((a1A + a2A) * (bA + 1))) := by rw [mul_assoc, Finset.sum_mul]
          _ ≤ 2 * ∑ _M ∈ BadA, Fintype.card Ω := Nat.mul_le_mul_left 2 (Finset.sum_le_sum hfiberA)
          _ = (2 * BadA.card) * Fintype.card Ω := by simp [mul_assoc]
          _ < 2 ^ ((a1A + a2A) * (bA + 1)) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right h2Bad hΩ_pos
          _ = Fintype.card Ω * 2 ^ ((a1A + a2A) * (bA + 1)) := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
  -- Symmetrically bound 2 * ∑ ω, cntB ω < |Ω|
  have hsumB_lt : 2 * (∑ ω : Ω, cntB ω) < Fintype.card Ω := by
    have hswap : ∑ ω : Ω, cntB ω =
        ∑ N ∈ BadB, (Finset.univ.filter fun ω : Ω => hitB ω N).card := by
      simp only [cntB, Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap]
    rcases hB_cond with hB0 | hBle
    · have hEmpty : BadB = ∅ := by
        ext N; simp only [BadB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hN, hrk⟩
        have hbot : HBT = ⊥ := Submodule.finrank_eq_zero.mp hB0
        rw [hbot, Submodule.mem_bot] at hN; rw [hN, Matrix.rank_zero] at hrk; omega
      rw [hEmpty, Finset.sum_empty, mul_zero]; exact hΩ_pos
    · have hfiberB : ∀ N ∈ BadB,
          (Finset.univ.filter fun ω : Ω => hitB ω N).card * 2 ^ ((a1B + a2B) * (bB + 1)) ≤
            Fintype.card Ω := by
        intro N hN
        have hNrk : bB + 1 ≤ Matrix.rank N := (Finset.mem_filter.mp hN).2.2
        have hprod_card : (Finset.univ.filter fun ω : Ω => hitB ω N).card =
            (Finset.univ.filter fun g : GL2 n =>
              ∀ j : Fin a2B, (fun r => (gl2DualEquiv n g).1 r ⟨a2A + j.1, by omega⟩) ∈
                LinearMap.ker N.mulVecLin).card *
            2 ^ (a1A * n) *
            (Finset.univ.filter fun u : Fin a1B → Fin n → ZMod 2 =>
              ∀ i : Fin a1B, Nᵀ.mulVec (u i) = 0).card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe]
          have hcA : 2 ^ (a1A * n) = Fintype.card (Fin a1A → Fin n → ZMod 2) := by
            simp [ZMod.card, ← pow_mul, mul_comm]
          rw [hcA, ← Fintype.card_prod, ← Fintype.card_prod]
          exact Fintype.card_congr
            { toFun := fun ⟨⟨g, u1, u2⟩, h⟩ =>
                let h' := (Finset.mem_filter.mp h).2
                ((⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => LinearMap.mem_ker.mpr (h'.2 j)⟩⟩,
                  u1),
                 ⟨u2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1⟩⟩)
              invFun := fun ⟨⟨⟨g, hg⟩, u1⟩, ⟨u2, hu2⟩⟩ =>
                ⟨(g, u1, u2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨(Finset.mem_filter.mp hu2).2,
                   fun j => LinearMap.mem_ker.mp ((Finset.mem_filter.mp hg).2 j)⟩⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hker_dim : n - Module.finrank (ZMod 2) (LinearMap.ker N.mulVecLin) = Matrix.rank N := by
          have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
          rw [Module.finrank_fin_fun] at hrn
          have hrk_eq : Module.finrank (ZMod 2) (LinearMap.range N.mulVecLin) = Matrix.rank N := rfl
          omega
        have hGL_le := gl2_dual_shifted_cols_in_subspace_card_le (off := a2A) (a := a2B) ha2
          (LinearMap.ker N.mulVecLin)
        rw [hker_dim] at hGL_le
        have hU_eq := hU_fiber a1B N
        have hpow_le : 2 ^ ((a1B + a2B) * (bB + 1)) ≤ 2 ^ (a2B * Matrix.rank N) * 2 ^ (a1B * Matrix.rank N) := by
          rw [← pow_add, ← add_mul, add_comm a2B a1B]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hNrk)
        rw [hprod_card, hΩ_card]
        calc _ ≤ ((Finset.univ.filter fun g : GL2 n =>
                ∀ j : Fin a2B, (fun r => (gl2DualEquiv n g).1 r ⟨a2A + j.1, by omega⟩) ∈
                  LinearMap.ker N.mulVecLin).card * 2 ^ (a1A * n) *
              (Finset.univ.filter fun u : Fin a1B → Fin n → ZMod 2 =>
                ∀ i : Fin a1B, Nᵀ.mulVec (u i) = 0).card) *
              (2 ^ (a2B * Matrix.rank N) * 2 ^ (a1B * Matrix.rank N)) := Nat.mul_le_mul_left _ hpow_le
          _ = ((Finset.univ.filter fun g : GL2 n =>
                ∀ j : Fin a2B, (fun r => (gl2DualEquiv n g).1 r ⟨a2A + j.1, by omega⟩) ∈
                  LinearMap.ker N.mulVecLin).card * 2 ^ (a2B * Matrix.rank N)) *
              2 ^ (a1A * n) *
              ((Finset.univ.filter fun u : Fin a1B → Fin n → ZMod 2 =>
                ∀ i : Fin a1B, Nᵀ.mulVec (u i) = 0).card * 2 ^ (a1B * Matrix.rank N)) := by ring
          _ ≤ Fintype.card (GL2 n) * 2 ^ (a1A * n) * 2 ^ (a1B * n) := by
              rw [hU_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hGL_le)
      have hBadB_lt : BadB.card < 2 ^ Module.finrank (ZMod 2) HBT := by
        have h0_not : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∉ BadB := by
          simp [BadB, Matrix.rank_zero]
        have hsub : BadB ⊂ Finset.univ.filter (· ∈ HBT) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun N hN =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hN).2.1⟩, fun heq => ?_⟩
          have h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∈ Finset.univ.filter (· ∈ HBT) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, HBT.zero_mem⟩
          rw [← heq] at h0; exact h0_not h0
        have hcard_HB : (Finset.univ.filter (· ∈ HBT)).card = 2 ^ Module.finrank (ZMod 2) HBT := by
          have h1 : (Finset.univ.filter (· ∈ HBT)).card = Fintype.card HBT := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1]
          simpa [Nat.card_eq_fintype_card, ZMod.card] using
            Module.card_eq_pow_finrank (K := ZMod 2) (V := HBT)
        rw [← hcard_HB]
        exact Finset.card_lt_card hsub
      have h2Bad : 2 * BadB.card < 2 ^ ((a1B + a2B) * (bB + 1)) := by
        calc 2 * BadB.card < 2 * 2 ^ Module.finrank (ZMod 2) HBT := Nat.mul_lt_mul_of_pos_left hBadB_lt (by norm_num)
          _ = 2 ^ (Module.finrank (ZMod 2) HBT + 1) := by rw [pow_succ']
          _ ≤ 2 ^ ((a1B + a2B) * (bB + 1)) := Nat.pow_le_pow_right (by norm_num) hBle
      have hmul_lt : 2 * (∑ N ∈ BadB, (Finset.univ.filter fun ω : Ω => hitB ω N).card) *
          2 ^ ((a1B + a2B) * (bB + 1)) < Fintype.card Ω * 2 ^ ((a1B + a2B) * (bB + 1)) := by
        calc 2 * (∑ N ∈ BadB, (Finset.univ.filter fun ω : Ω => hitB ω N).card) *
              2 ^ ((a1B + a2B) * (bB + 1))
            = 2 * ∑ N ∈ BadB, ((Finset.univ.filter fun ω : Ω => hitB ω N).card *
                2 ^ ((a1B + a2B) * (bB + 1))) := by rw [mul_assoc, Finset.sum_mul]
          _ ≤ 2 * ∑ _N ∈ BadB, Fintype.card Ω := Nat.mul_le_mul_left 2 (Finset.sum_le_sum hfiberB)
          _ = (2 * BadB.card) * Fintype.card Ω := by simp [mul_assoc]
          _ < 2 ^ ((a1B + a2B) * (bB + 1)) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right h2Bad hΩ_pos
          _ = Fintype.card Ω * 2 ^ ((a1B + a2B) * (bB + 1)) := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
  -- Combine by pigeonhole: ∑ ω, (cntA ω + cntB ω) < |Ω|, so some ω has cntA ω = 0 ∧ cntB ω = 0!
  have htot_lt : ∑ ω : Ω, (cntA ω + cntB ω) < Fintype.card Ω := by
    rw [Finset.sum_add_distrib]; omega
  have hex : ∃ ω : Ω, cntA ω + cntB ω = 0 := by
    by_contra hall
    push Not at hall
    have hge : Fintype.card Ω ≤ ∑ ω : Ω, (cntA ω + cntB ω) := by
      calc Fintype.card Ω = ∑ _ω : Ω, 1 := by simp
        _ ≤ ∑ ω : Ω, (cntA ω + cntB ω) := Finset.sum_le_sum fun ω _ => Nat.pos_of_ne_zero (hall ω)
    omega
  rcases hex with ⟨⟨g, uA, uB⟩, hzero⟩
  have hcntA0 : cntA (g, uA, uB) = 0 := by omega
  have hcntB0 : cntB (g, uA, uB) = 0 := by omega
  let vA : Fin a2A → (Fin n → ZMod 2) := fun j r => g.1 r ⟨j.1, by omega⟩
  let vB : Fin a2B → (Fin n → ZMod 2) := fun j r => (gl2DualEquiv n g).1 r ⟨a2A + j.1, by omega⟩
  let U1A := Submodule.span (ZMod 2) (Set.range uA)
  let V1A := Submodule.span (ZMod 2) (Set.range vA)
  let U1B := Submodule.span (ZMod 2) (Set.range uB)
  let V1B := Submodule.span (ZMod 2) (Set.range vB)
  have finrank_range_le : ∀ {k : ℕ} (f : Fin k → (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) ≤ k := by
    intro k f
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range f)
    have h2 : (Set.range f).toFinset.card ≤ k := by
      calc (Set.range f).toFinset.card = (Finset.univ.image f).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = k := Fintype.card_fin k
    simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
  refine ⟨U1A, V1A, U1B, V1B, finrank_range_le uA, finrank_range_le vA,
    finrank_range_le uB, finrank_range_le vB, ?_, ?_, ?_⟩
  · -- V1A ⊥ V1B!
    intro v hv w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hv hw
    rcases hv with ⟨cv, rfl⟩; rcases hw with ⟨cw, rfl⟩
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_dotProduct, dotProduct_sum]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [dotProduct_smul]
    have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨a2A + j.1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [gl2_col_dot_dual_eq_zero g hne, smul_zero]
  · -- Every surviving M ∈ HA has rank M ≤ bA!
    intro M hM hMU hMV
    by_contra hgt; push Not at hgt
    have hmem : M ∈ BadA.filter fun M => hitA (g, uA, uB) M :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM, hgt⟩,
        fun i => hMU (uA i) (Submodule.subset_span ⟨i, rfl⟩),
        fun j => hMV (vA j) (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hpos : 0 < cntA (g, uA, uB) := Finset.card_pos.mpr ⟨M, hmem⟩
    omega
  · -- Every surviving N ∈ HBT has rank N ≤ bB!
    intro N hN hNU hNV
    by_contra hgt; push Not at hgt
    have hmem : N ∈ BadB.filter fun N => hitB (g, uA, uB) N :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN, hgt⟩,
        fun i => hNU (uB i) (Submodule.subset_span ⟨i, rfl⟩),
        fun j => hNV (vB j) (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hpos : 0 < cntB (g, uA, uB) := Finset.card_pos.mpr ⟨N, hmem⟩
    omega

/-! ### 2.3 Two-Sided Inner-Cut Linear Correction (`U ⊗ 𝔽₂^n + 𝔽₂^n ⊗ V₁`) -/

/-- **Two-Sided Inner-Cut Correction Theorem:**
Given `H ≤ 𝔽₂^{n×n}` and subspaces `U₁, V₁ ≤ 𝔽₂^n` such that every `M ∈ H` satisfying
`Mᵀ U₁ = 0` and `M V₁ = 0` has `rank M ≤ b`, there exist:
- an outer correction subspace `U ≤ 𝔽₂^n` with `dim U ≤ dim U₁ + b`,
- an inner forbidden subspace `W ≤ 𝔽₂^n` with `dim W ≤ b`,
- linear correction maps `Γ₁ : dataSubspace (vecPerp W) →ₗ corrSubspace U` and
  `Γ₂ : dataSubspace (vecPerp W) →ₗ dataSubspace V₁`
such that `A₀ + Γ₁ A₀ + Γ₂ A₀ ∈ matPerp H` for every `A₀ ∈ dataSubspace (vecPerp W)`. -/
theorem stepB_two_sided_correction {n b : ℕ}
    (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (U₁ V₁ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hrk : ∀ M ∈ H, (∀ u ∈ U₁, Mᵀ.mulVec u = 0) → (∀ v ∈ V₁, M.mulVec v = 0) → Matrix.rank M ≤ b) :
    ∃ (U W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) U₁ + b ∧
      Module.finrank (ZMod 2) W ≤ b ∧
      ∃ (Γ₁ : dataSubspace (vecPerp W) →ₗ[ZMod 2] corrSubspace U)
        (Γ₂ : dataSubspace (vecPerp W) →ₗ[ZMod 2] dataSubspace V₁),
        ∀ A₀ : dataSubspace (vecPerp W), A₀.1 + (Γ₁ A₀).1 + (Γ₂ A₀).1 ∈ matPerp H := by
  classical
  let H' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    H ⊓ matPerp (corrSubspace U₁) ⊓ matPerp (dataSubspace V₁)
  let sH' : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := Finset.univ.filter (· ∈ H')
  have hsH'_ne : sH'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H'.zero_mem⟩⟩
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ := Finset.exists_max_image sH' Matrix.rank hsH'_ne
  have hMstar_H' : Mstar ∈ H' := (Finset.mem_filter.mp hMstar_mem).2
  set r := Matrix.rank Mstar
  have hr_le : r ≤ b := hrk Mstar hMstar_H'.1.1
    ((mem_matPerp_corrSubspace_iff U₁ Mstar).mp hMstar_H'.1.2)
    ((mem_matPerp_dataSubspace_iff V₁ Mstar).mp hMstar_H'.2)
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range Mstarᵀ.mulVecLin
  have hW_dim : Module.finrank (ZMod 2) W = r := by
    change Matrix.rank Mstarᵀ = Matrix.rank Mstar; exact Matrix.rank_transpose Mstar
  let bW : Module.Basis (Fin r) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hW_dim
  choose v hv using fun i : Fin r => (bW i).2
  let U₂ : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := U₁ ⊔ U₂
  have hU₂_dim : Module.finrank (ZMod 2) U₂ ≤ r := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range v)
    have h2 : (Set.range v).toFinset.card ≤ r := by
      calc (Set.range v).toFinset.card = (Finset.univ.image v).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
  have hU_dim : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) U₁ + b := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    show Module.finrank (ZMod 2) ↥(U₁ ⊔ U₂) ≤ _; omega
  -- Every immune N ∈ H ⊓ matPerp (corrSubspace U) ⊓ matPerp (dataSubspace V₁) has range Nᵀ ≤ W!
  have himmune : ∀ N ∈ H ⊓ matPerp (corrSubspace U) ⊓ matPerp (dataSubspace V₁),
      LinearMap.range Nᵀ.mulVecLin ≤ W := by
    intro N ⟨⟨hNH, hNU⟩, hNV⟩
    change N ∈ H at hNH
    change N ∈ matPerp (corrSubspace U) at hNU
    change N ∈ matPerp (dataSubspace V₁) at hNV
    rw [mem_matPerp_corrSubspace_iff] at hNU
    have hNH' : N ∈ H' := ⟨⟨hNH, (mem_matPerp_corrSubspace_iff U₁ N).mpr fun x hx =>
      hNU x (Submodule.mem_sup_left hx)⟩, hNV⟩
    have hsum_H' : Mstar + N ∈ H' := H'.add_mem hMstar_H' hNH'
    have hsum_rk : Matrix.rank (Mstar + N) ≤ r :=
      hMstar_max (Mstar + N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_H'⟩)
    have hW_le_sum : W ≤ LinearMap.range (Mstar + N)ᵀ.mulVecLin := by
      intro w hw
      have hw_eq : w = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
        have hsp := (bW.sum_repr ⟨w, hw⟩).symm
        calc w = (∑ i : Fin r, bW.repr ⟨w, hw⟩ i • bW i).1 := congrArg Subtype.val hsp
          _ = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • (bW i).1 := by rw [Submodule.coe_sum]; rfl
      rw [hw_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨v i, ?_⟩
      change (Mstar + N)ᵀ.mulVec (v i) = (bW i).1
      have hvi : Mstarᵀ.mulVec (v i) = (bW i).1 := hv i
      rw [Matrix.transpose_add, Matrix.add_mulVec, hvi,
          hNU (v i) (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)), add_zero]
    have hsum_dim : Module.finrank (ZMod 2) (LinearMap.range (Mstar + N)ᵀ.mulVecLin) ≤
        Module.finrank (ZMod 2) W := by
      have hrkT : Module.finrank (ZMod 2) (LinearMap.range (Mstar + N)ᵀ.mulVecLin) = Matrix.rank (Mstar + N) := by
        change Matrix.rank (Mstar + N)ᵀ = Matrix.rank (Mstar + N); exact Matrix.rank_transpose _
      rw [hrkT, hW_dim]; exact hsum_rk
    have hW_eq_sum : W = LinearMap.range (Mstar + N)ᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hW_le_sum
        (le_antisymm (Submodule.finrank_mono hW_le_sum) hsum_dim)
    rintro _ ⟨x, rfl⟩
    have h1 : (Mstar + N)ᵀ.mulVecLin x ∈ W := by rw [hW_eq_sum]; exact ⟨x, rfl⟩
    have h2 : Mstarᵀ.mulVecLin x ∈ W := ⟨x, rfl⟩
    have hadd : (Mstar + N)ᵀ.mulVecLin x + Mstarᵀ.mulVecLin x = Nᵀ.mulVecLin x := by
      funext j
      simp only [Matrix.mulVecLin_apply, Pi.add_apply, Matrix.transpose_add, Matrix.add_mulVec]
      calc (Mstarᵀ.mulVec x j + Nᵀ.mulVec x j) + Mstarᵀ.mulVec x j
          = (Mstarᵀ.mulVec x j + Mstarᵀ.mulVec x j) + Nᵀ.mulVec x j := by ring
        _ = Nᵀ.mulVec x j := by rw [zmod2_add_self, zero_add]
    rw [← hadd]; exact W.add_mem h1 h2
  have hdata_le : dataSubspace (vecPerp W) ≤ matPerp H ⊔ corrSubspace U ⊔ dataSubspace V₁ := by
    intro A₀ hA₀
    have hperp : A₀ ∈ matPerp (H ⊓ matPerp (corrSubspace U) ⊓ matPerp (dataSubspace V₁)) := by
      intro N hN
      unfold matDot
      refine Finset.sum_eq_zero fun i _ => ?_
      have hrow_W : N i ∈ W := by
        have hmem : Nᵀ.mulVecLin (Pi.single i 1) ∈ W := himmune N hN ⟨Pi.single i 1, rfl⟩
        have heq : Nᵀ.mulVecLin (Pi.single i 1) = N i := by funext j; simp
        rwa [heq] at hmem
      exact hA₀ i (N i) hrow_W
    rw [matPerp_inf, matPerp_inf, matPerp_matPerp, matPerp_matPerp] at hperp
    exact hperp
  let bD := Module.finBasis (ZMod 2) (dataSubspace (vecPerp W))
  have hex_corr : ∀ t, ∃ p : corrSubspace U × dataSubspace V₁,
      (bD t).1 + p.1.1 + p.2.1 ∈ matPerp H := by
    intro t
    have hmem := hdata_le (bD t).2
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨A12, hA12, C₂, hC₂, hsum1⟩
    rw [Submodule.mem_sup] at hA12
    rcases hA12 with ⟨A', hA', C₁, hC₁, hsum2⟩
    refine ⟨(⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩), ?_⟩
    have heq : (bD t).1 + C₁ + C₂ = A' := by
      rw [← hsum1, ← hsum2]
      ext i j; simp only [Matrix.add_apply]
      calc A' i j + C₁ i j + C₂ i j + C₁ i j + C₂ i j
          = A' i j + (C₁ i j + C₁ i j) + (C₂ i j + C₂ i j) := by ring
        _ = A' i j := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    rw [heq]; exact hA'
  choose corrPair hcorrPair using hex_corr
  let Γ₁ : dataSubspace (vecPerp W) →ₗ[ZMod 2] corrSubspace U :=
    bD.constr (ZMod 2) (fun t => (corrPair t).1)
  let Γ₂ : dataSubspace (vecPerp W) →ₗ[ZMod 2] dataSubspace V₁ :=
    bD.constr (ZMod 2) (fun t => (corrPair t).2)
  refine ⟨U, W, hU_dim, by omega, Γ₁, Γ₂, fun A₀ => ?_⟩
  have hrep : A₀ = ∑ t, bD.repr A₀ t • bD t := (bD.sum_repr A₀).symm
  have hA₀_val : A₀.1 = ∑ t, bD.repr A₀ t • (bD t).1 := by
    calc A₀.1 = (∑ t, bD.repr A₀ t • bD t).1 := congrArg Subtype.val hrep
      _ = ∑ t, bD.repr A₀ t • (bD t).1 := by rw [Submodule.coe_sum]; rfl
  have hΓ₁_val : (Γ₁ A₀).1 = ∑ t, bD.repr A₀ t • (corrPair t).1.1 := by
    have h1 : Γ₁ A₀ = ∑ t, bD.repr A₀ t • (corrPair t).1 := by
      conv_lhs => rw [hrep]; rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [map_smul, Module.Basis.constr_basis]
    simpa using congrArg Subtype.val h1
  have hΓ₂_val : (Γ₂ A₀).1 = ∑ t, bD.repr A₀ t • (corrPair t).2.1 := by
    have h1 : Γ₂ A₀ = ∑ t, bD.repr A₀ t • (corrPair t).2 := by
      conv_lhs => rw [hrep]; rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [map_smul, Module.Basis.constr_basis]
    simpa using congrArg Subtype.val h1
  rw [hA₀_val, hΓ₁_val, hΓ₂_val, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [← smul_add, ← smul_add]
  exact (matPerp H).smul_mem _ (hcorrPair t)

/-! ### 2.4 Rectangular Outer Projections, Inner Dual Lists, & Polarized Constraint Splitting -/

/-- General outer projection `P ∈ 𝔽₂^{k×n}` (rows in `U^⊥`) and right inverse `L ∈ 𝔽₂^{n×k}`
with `P * L = I_k`, for any `k ≤ n - finrank U`. -/
lemma exists_outer_proj_right_inv_gen {n k : ℕ}
    (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hk : k + Module.finrank (ZMod 2) U ≤ n) :
    ∃ (P : Matrix (Fin k) (Fin n) (ZMod 2)) (L : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ i : Fin k, P i ∈ vecPerp U) ∧ P * L = 1 := by
  have hperp_dim : k ≤ Module.finrank (ZMod 2) (vecPerp U) := by
    have := finrank_vecPerp_add U; omega
  let b := Module.finBasis (ZMod 2) (vecPerp U)
  let P : Matrix (Fin k) (Fin n) (ZMod 2) :=
    fun i => (b ⟨i.1, lt_of_lt_of_le i.isLt hperp_dim⟩).1
  have hP_rows : ∀ i : Fin k, P i ∈ vecPerp U := fun i => (b ⟨i.1, _⟩).2
  have hP_surj : Function.Surjective P.mulVecLin := by
    have hli : LinearIndependent (ZMod 2) (fun i : Fin k => P i) := by
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin k => b ⟨i.1, lt_of_lt_of_le i.isLt hperp_dim⟩) :=
        b.linearIndependent.comp (fun i : Fin k => ⟨i.1, lt_of_lt_of_le i.isLt hperp_dim⟩)
          (fun a c h => Fin.ext (by simpa using congrArg Fin.val h))
      exact h1.map' (vecPerp U).subtype (Submodule.ker_subtype _)
    have hker : LinearMap.ker Pᵀ.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc; rw [LinearMap.mem_ker] at hc
      have hsum : ∑ i : Fin k, c i • P i = 0 := by
        funext j
        have hj := congrFun hc j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at hj
        simpa [Finset.sum_apply, mul_comm] using hj
      funext i; exact Fintype.linearIndependent_iff.mp hli c hsum i
    have hrkT : Matrix.rank Pᵀ = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Pᵀ.mulVecLin
      rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn; exact hrn
    have hrk : Module.finrank (ZMod 2) (LinearMap.range P.mulVecLin) = k := by
      change Matrix.rank P = k; rw [← Matrix.rank_transpose, hrkT]
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by rw [hrk, Module.finrank_fin_fun]))
  choose colL hcolL using fun j : Fin k => hP_surj (Pi.single j (1 : ZMod 2))
  let L : Matrix (Fin n) (Fin k) (ZMod 2) := fun r j => colL j r
  refine ⟨P, L, hP_rows, ?_⟩
  ext i j
  have hmul : (P * L) i j = P.mulVecLin (colL j) i := by rw [Matrix.mul_apply]; rfl
  rw [hmul, hcolL j]; simp [Matrix.one_apply, Pi.single_apply]

/-- General inner dual lists `S ∈ 𝔽₂^{k×n}` (rows in `WA^⊥`) and `T ∈ 𝔽₂^{n×k}` (cols in `WB^⊥`)
with `S * T = I_k`, for any `k + finrank WA + finrank WB ≤ n` (handles `𝔽₂` self-orthogonality!). -/
lemma exists_inner_dual_lists_gen {n k : ℕ}
    (WA WB : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hk : k + Module.finrank (ZMod 2) WA + Module.finrank (ZMod 2) WB ≤ n) :
    ∃ (S : Matrix (Fin k) (Fin n) (ZMod 2)) (T : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ i : Fin k, S i ∈ vecPerp WA) ∧
      (∀ j : Fin k, (fun r => T r j) ∈ vecPerp WB) ∧
      S * T = 1 := by
  let bWB := Module.finBasis (ZMod 2) (vecPerp WB)
  let dB := Module.finrank (ZMod 2) (vecPerp WB)
  let Ψ : vecPerp WA →ₗ[ZMod 2] (Fin dB → ZMod 2) :=
    { toFun := fun x j => dotProduct x.1 (bWB j).1
      map_add' := fun x₁ x₂ => by funext j; exact add_dotProduct _ _ _
      map_smul' := fun c x => by funext j; simp [smul_dotProduct] }
  have hker_le : (LinearMap.ker Ψ).map (vecPerp WA).subtype ≤ WB := by
    rintro v ⟨x, hx, rfl⟩
    change x ∈ LinearMap.ker Ψ at hx
    rw [LinearMap.mem_ker] at hx
    have hmem : x.1 ∈ vecPerp (vecPerp WB) := by
      intro y hy
      have hy_eq : y = ∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • (bWB j).1 := by
        have hr := (bWB.sum_repr ⟨y, hy⟩).symm
        calc y = (∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • bWB j).1 := congrArg Subtype.val hr
          _ = ∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • (bWB j).1 := by rw [Submodule.coe_sum]; rfl
      rw [hy_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_dotProduct, dotProduct_comm]
      have hj := congrFun hx j
      change dotProduct x.1 (bWB j).1 = 0 at hj
      rw [hj, smul_zero]
    rwa [vecPerp_vecPerp] at hmem
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≤ Module.finrank (ZMod 2) WB := by
    rw [← Submodule.finrank_map_subtype_eq (vecPerp WA) (LinearMap.ker Ψ)]
    exact Submodule.finrank_mono hker_le
  have hrange_dim : k ≤ Module.finrank (ZMod 2) (LinearMap.range Ψ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hWA_perp := finrank_vecPerp_add WA
    omega
  let bR := Module.finBasis (ZMod 2) (LinearMap.range Ψ)
  choose sVec hsVec using fun i : Fin k => (bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩).2
  let θ : vecPerp WB →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun y i => dotProduct (sVec i).1 y.1
      map_add' := fun y₁ y₂ => by funext i; exact dotProduct_add _ _ _
      map_smul' := fun c y => by funext i; simp [dotProduct_smul] }
  have hθ_surj : Function.Surjective θ := by
    have hperp_bot : vecPerp (LinearMap.range θ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hlin : ∑ i : Fin k, c i • (bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩) = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum]; funext j
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Finset.sum_apply, Submodule.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        have hcy := hc (θ (bWB j)) ⟨bWB j, rfl⟩
        have hterm : ∀ i : Fin k, c i * (bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩).1 j =
            θ (bWB j) i * c i := fun i => by rw [← hsVec i, mul_comm]; rfl
        simp_rw [hterm]; exact hcy
      have hli : LinearIndependent (ZMod 2)
          (fun i : Fin k => bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩) :=
        bR.linearIndependent.comp (fun i : Fin k => ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩)
          (fun a d h => Fin.ext (by simpa using congrArg Fin.val h))
      funext i; exact Fintype.linearIndependent_iff.mp hli c hlin i
    have hdim_r : Module.finrank (ZMod 2) (LinearMap.range θ) = k := by
      have hp := finrank_vecPerp_add (LinearMap.range θ)
      rw [hperp_bot, finrank_bot, zero_add] at hp; exact hp
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by rw [hdim_r, Module.finrank_fin_fun]))
  choose tVec htVec using fun j : Fin k => hθ_surj (Pi.single j (1 : ZMod 2))
  let S : Matrix (Fin k) (Fin n) (ZMod 2) := fun i => (sVec i).1
  let T : Matrix (Fin n) (Fin k) (ZMod 2) := fun r j => (tVec j).1 r
  refine ⟨S, T, fun i => (sVec i).2, fun j => (tVec j).2, ?_⟩
  ext i j
  have hmul : (S * T) i j = θ (tVec j) i := by rw [Matrix.mul_apply]; rfl
  rw [hmul, htVec j]; simp [Matrix.one_apply, Pi.single_apply]

/-- **[POLARIZED CONSTRAINT SPLITTING — Exact Rank-Nullity Elimination of `(A, B)`-Coupling]:**
Given ANY subspace `V ≤ 𝔽₂^{n×n} × 𝔽₂^{n×n}` of codimension `h = 2 n² - dim V`, define:
- `VA = { A | (A, 0) ∈ V }`, `HA = matPerp VA` (`dim HA = hA`),
- `piBV = { B | ∃ A, (A, B) ∈ V }`, `HBT = matPerp { Bᵀ | B ∈ piBV }` (`dim HBT = hB`).
Then **`hA + hB = h`** EXACTLY, and there exists an `𝔽₂`-linear section `Λ : piBV →ₗ 𝔽₂^{n×n}`
such that `(Λ B, B.1) ∈ V` for all `B ∈ piBV`! -/
theorem polarized_constraint_split {n : ℕ}
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2))) :
    ∃ (HA HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
      (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
      Module.finrank (ZMod 2) HA + Module.finrank (ZMod 2) HBT =
        (n * n + n * n) - Module.finrank (ZMod 2) V ∧
      (∀ A ∈ matPerp HA, (A, 0) ∈ V) ∧
      (∀ B : Matrix (Fin n) (Fin n) (ZMod 2), Bᵀ ∈ matPerp HBT → (Λ B, B) ∈ V) := by
  classical
  let πB : V →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    (LinearMap.snd (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) (Matrix (Fin n) (Fin n) (ZMod 2))).comp V.subtype
  let VA : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { A | (A, 0) ∈ V }
      zero_mem' := V.zero_mem
      add_mem' := fun h1 h2 => by simpa using V.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using V.smul_mem c h }
  let piBV : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := LinearMap.range πB
  let trEquiv : Matrix (Fin n) (Fin n) (ZMod 2) ≃ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := Matrix.transpose, invFun := Matrix.transpose
      map_add' := Matrix.transpose_add, map_smul' := Matrix.transpose_smul
      left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose }
  let piBVT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := piBV.map trEquiv.toLinearMap
  let HA := matPerp VA
  let HBT := matPerp piBVT
  -- Prove finrank VA = finrank (ker πB)
  have hVA_dim : Module.finrank (ZMod 2) VA = Module.finrank (ZMod 2) (LinearMap.ker πB) := by
    let eKer : VA ≃ₗ[ZMod 2] LinearMap.ker πB :=
      { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
        invFun := fun x => ⟨x.1.1.1, by
          have h0 : x.1.1.2 = 0 := x.2
          have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
          rwa [h0] at hx⟩
        map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
        map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
        left_inv := fun _ => rfl
        right_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · rfl
          · exact x.2.symm }
    exact eKer.finrank_eq
  have hpiBVT_dim : Module.finrank (ZMod 2) piBVT = Module.finrank (ZMod 2) piBV :=
    LinearEquiv.finrank_map_eq trEquiv piBV
  have hrn : Module.finrank (ZMod 2) piBV + Module.finrank (ZMod 2) VA = Module.finrank (ZMod 2) V := by
    rw [hVA_dim]; exact LinearMap.finrank_range_add_finrank_ker πB
  have hpA := finrank_matPerp_add VA
  have hpB := finrank_matPerp_add piBVT
  have hV_le : Module.finrank (ZMod 2) V ≤ n * n + n * n := by
    have h1 := Submodule.finrank_le V
    have h2 : Module.finrank (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) =
        n * n + n * n := by
      rw [Module.finrank_prod, (matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun]
    omega
  -- Construct linear section Λ : Matrix →ₗ Matrix such that B ∈ piBV → (Λ B, B) ∈ V
  let bB := Module.finBasis (ZMod 2) piBV
  have hex_lift : ∀ t, ∃ A : Matrix (Fin n) (Fin n) (ZMod 2), (A, (bB t).1) ∈ V := by
    intro t
    rcases (bB t).2 with ⟨⟨⟨A, B⟩, hAB⟩, hBeq⟩
    change B = (bB t).1 at hBeq
    exact ⟨A, by rwa [← hBeq]⟩
  choose liftBasis hliftBasis using hex_lift
  let Λsub : piBV →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) := bB.constr (ZMod 2) liftBasis
  obtain ⟨proj, hproj⟩ := LinearMap.exists_leftInverse_of_injective piBV.subtype (Submodule.ker_subtype piBV)
  let Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) := Λsub.comp proj
  refine ⟨HA, HBT, Λ, ?_, ?_, ?_⟩
  · change Module.finrank (ZMod 2) (matPerp VA) + Module.finrank (ZMod 2) (matPerp piBVT) = _; omega
  · intro A hA
    rw [matPerp_matPerp] at hA; exact hA
  · intro B hBT
    rw [matPerp_matPerp] at hBT
    have hB_mem : B ∈ piBV := by
      rcases hBT with ⟨B', hB', htr⟩
      change B'ᵀ = Bᵀ at htr
      have heq : B = B' := by
        calc B = (Bᵀ)ᵀ := (Matrix.transpose_transpose B).symm
          _ = (B'ᵀ)ᵀ := by rw [← htr]
          _ = B' := Matrix.transpose_transpose B'
      rwa [heq]
    have hΛB : Λ B = Λsub ⟨B, hB_mem⟩ := by
      change Λsub (proj B) = Λsub ⟨B, hB_mem⟩
      have hp : proj B = ⟨B, hB_mem⟩ := LinearMap.congr_fun hproj ⟨B, hB_mem⟩
      rw [hp]
    rw [hΛB]
    have hrep : (⟨B, hB_mem⟩ : piBV) = ∑ t, bB.repr ⟨B, hB_mem⟩ t • bB t := (bB.sum_repr ⟨B, hB_mem⟩).symm
    have hB_sum : B = ∑ t, bB.repr ⟨B, hB_mem⟩ t • (bB t).1 := by
      calc B = (∑ t, bB.repr ⟨B, hB_mem⟩ t • bB t).1 := congrArg Subtype.val hrep
        _ = ∑ t, bB.repr ⟨B, hB_mem⟩ t • (bB t).1 := by rw [Submodule.coe_sum]; rfl
    have hΛ_sum : Λsub ⟨B, hB_mem⟩ = ∑ t, bB.repr ⟨B, hB_mem⟩ t • liftBasis t := by
      conv_lhs => rw [hrep]; rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [map_smul, Module.Basis.constr_basis]
    have hpair : (Λsub ⟨B, hB_mem⟩, B) = ∑ t, bB.repr ⟨B, hB_mem⟩ t • (liftBasis t, (bB t).1) := by
      apply Prod.ext
      · exact hΛ_sum.trans (by rw [Prod.fst_sum]; rfl)
      · exact hB_sum.trans (by rw [Prod.snd_sum]; rfl)
    rw [hpair]
    exact Submodule.sum_mem _ fun t _ => V.smul_mem _ (hliftBasis t)

/-! ### 2.5 [HEADLINE A1] Polarized Orthogonal-Pair Step B Extraction (Rectangular & Square `k = n - ⌈√(2h)⌉`) -/

/-- **General Parameterized Polarized Rectangular Step B Extraction over `𝔽₂`:**
Given ANY subspace `V ≤ 𝔽₂^{n×n} × 𝔽₂^{n×n}` and splitting `(HA, HBT, Λ)` from `polarized_constraint_split`
(or directly from any valid parameters `(a1A, a2A, bA)`, `(a1B, a2B, bB)`):
extracts linear embeddings `ΦA : 𝔽₂^{k₁×k₂} →ₗ 𝔽₂^{n×n}`, `ΦB : 𝔽₂^{k₂×k₃} →ₗ 𝔽₂^{n×n}`,
linear lift `Λ : 𝔽₂^{n×n} →ₗ 𝔽₂^{n×n}`, and outer projections `P ∈ 𝔽₂^{k₁×n}`, `Q ∈ 𝔽₂^{n×k₃}`
such that:
1. `(ΦA X + Λ (ΦB Y), ΦB Y) ∈ V` for ALL `X, Y`, AND
2. `P * (ΦA X * ΦB Y) * Q = X * Y` identically (so the polar form of `P * (A * B) * Q` equals `X * Y`)! -/
theorem polarized_stepB_rect_extraction {n a1A a2A bA a1B a2B bB k₁ k₂ k₃ : ℕ}
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)))
    (HA HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ matPerp HA, (A, 0) ∈ V)
    (hVB : ∀ B : Matrix (Fin n) (Fin n) (ZMod 2), Bᵀ ∈ matPerp HBT → (Λ B, B) ∈ V)
    (ha2 : a2A + a2B ≤ n)
    (hA_cond : Module.finrank (ZMod 2) HA = 0 ∨
      Module.finrank (ZMod 2) HA + 1 ≤ (a1A + a2A) * (bA + 1))
    (hB_cond : Module.finrank (ZMod 2) HBT = 0 ∨
      Module.finrank (ZMod 2) HBT + 1 ≤ (a1B + a2B) * (bB + 1))
    (hk₁ : k₁ + (a1A + bA) ≤ n)
    (hk₂ : k₂ + (bA + a2B) + (bB + a2A) ≤ n)
    (hk₃ : k₃ + (a1B + bB) ≤ n) :
    ∃ (ΦA : Matrix (Fin k₁) (Fin k₂) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (ΦB : Matrix (Fin k₂) (Fin k₃) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin k₁) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin k₃) (ZMod 2)),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  classical
  -- Step 1: Simultaneous orthogonal-pair rank drop
  obtain ⟨U1A, V1A, U1B, V1B, hU1A, hV1A, hU1B, hV1B, hV_orth, hrkA, hrkB⟩ :=
    stepB_simultaneous_orth_pair_rank_drop HA HBT ha2 hA_cond hB_cond
  -- Step 2: Two-sided inner-cut linear correction on HA and HBT
  obtain ⟨UA, WA, hUA, hWA, ΓA1, ΓA2, hΓA⟩ := stepB_two_sided_correction HA U1A V1A hrkA
  obtain ⟨UB, WB, hUB, hWB, ΓB1, ΓB2, hΓB⟩ := stepB_two_sided_correction HBT U1B V1B hrkB
  -- Step 3: Outer projections P (k₁ × n), L (n × k₁) and Qᵀ (k₃ × n), Rᵀ (n × k₃)
  obtain ⟨P, L, hP_rows, hPL⟩ := exists_outer_proj_right_inv_gen (k := k₁) UA (by omega)
  obtain ⟨QT, RT, hQT_rows, hQTRT⟩ := exists_outer_proj_right_inv_gen (k := k₃) UB (by omega)
  let Q : Matrix (Fin n) (Fin k₃) (ZMod 2) := QTᵀ
  let R : Matrix (Fin k₃) (Fin n) (ZMod 2) := RTᵀ
  have hRQ : R * Q = 1 := by
    calc R * Q = RTᵀ * QTᵀ := rfl
      _ = (QT * RT)ᵀ := (Matrix.transpose_mul QT RT).symm
      _ = (1 : Matrix (Fin k₃) (Fin k₃) (ZMod 2))ᵀ := by rw [hQTRT]
      _ = 1 := Matrix.transpose_one
  -- Step 4: Inner dual lists S (k₂ × n, rows in (WA ⊔ V1B)^⊥) and T (n × k₂, cols in (WB ⊔ V1A)^⊥)
  have hWA_forb : Module.finrank (ZMod 2) ↥(WA ⊔ V1B) ≤ bA + a2B := by
    have := Submodule.finrank_sup_add_finrank_inf_eq WA V1B; omega
  have hWB_forb : Module.finrank (ZMod 2) ↥(WB ⊔ V1A) ≤ bB + a2A := by
    have := Submodule.finrank_sup_add_finrank_inf_eq WB V1A; omega
  obtain ⟨S, T, hS_rows, hT_cols, hST⟩ :=
    exists_inner_dual_lists_gen (k := k₂) (WA ⊔ V1B) (WB ⊔ V1A) (by omega)
  -- Step 5: Data maps into dataSubspace (vecPerp WA) and dataSubspace (vecPerp WB)
  let dataA : Matrix (Fin k₁) (Fin k₂) (ZMod 2) →ₗ[ZMod 2] dataSubspace (vecPerp WA) :=
    { toFun := fun X => ⟨L * X * S, fun i => by
        have hrow : (L * X * S) i = ∑ b : Fin k₂, (L * X) i b • S b := by
          funext j; simp [Matrix.mul_apply, Finset.sum_apply]
        rw [hrow]
        exact Submodule.sum_mem _ fun b _ => (vecPerp WA).smul_mem _
          (fun w hw => hS_rows b w (Submodule.mem_sup_left hw))⟩
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  let dataBT : Matrix (Fin k₂) (Fin k₃) (ZMod 2) →ₗ[ZMod 2] dataSubspace (vecPerp WB) :=
    { toFun := fun Y => ⟨(T * Y * R)ᵀ, fun i => by
        have hrow : (T * Y * R)ᵀ i = ∑ a : Fin k₂, (Y * R) a i • (fun r => T r a) := by
          funext r
          simp only [Matrix.transpose_apply, Matrix.mul_assoc, Matrix.mul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hrow]
        exact Submodule.sum_mem _ fun a _ => (vecPerp WB).smul_mem _
          (fun w hw => hT_cols a w (Submodule.mem_sup_left hw))⟩
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [Matrix.transpose_smul]) }
  -- Step 6: Define ΦA and ΦB
  let ΦA : Matrix (Fin k₁) (Fin k₂) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun X => (dataA X).1 + (ΓA1 (dataA X)).1 + (ΓA2 (dataA X)).1
      map_add' := fun _ _ => by simp [map_add]; abel
      map_smul' := fun _ _ => by simp [map_smul, smul_add] }
  let ΦB : Matrix (Fin k₂) (Fin k₃) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun Y => T * Y * R + ((ΓB1 (dataBT Y)).1)ᵀ + ((ΓB2 (dataBT Y)).1)ᵀ
      map_add' := fun _ _ => by
        simp only [Matrix.mul_add, Matrix.add_mul, map_add, Submodule.coe_add, Matrix.transpose_add]; abel
      map_smul' := fun _ _ => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, Submodule.coe_smul,
          Matrix.transpose_smul, smul_add, RingHom.id_apply] }
  refine ⟨ΦA, ΦB, P, Q, ?_, ?_⟩
  · -- Verify (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V
    intro X Y
    have hA_mem : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ V := hVA (ΦA X) (hΓA (dataA X))
    have hBT_mem : (ΦB Y)ᵀ ∈ matPerp HBT := by
      have htr : (ΦB Y)ᵀ = (dataBT Y).1 + (ΓB1 (dataBT Y)).1 + (ΓB2 (dataBT Y)).1 := by
        simp [ΦB, dataBT, Matrix.transpose_add]
      rw [htr]; exact hΓB (dataBT Y)
    have hB_mem : (Λ (ΦB Y), ΦB Y) ∈ V := hVB (ΦB Y) hBT_mem
    have hsum := V.add_mem hA_mem hB_mem
    simpa using hsum
  · -- Verify P * (ΦA X * ΦB Y) * Q = X * Y (all 3 cross-terms vanish via V1A ⊥ V1B!)
    intro X Y
    let C₂ : Matrix (Fin n) (Fin n) (ZMod 2) := (ΓA2 (dataA X)).1
    let D₂ : Matrix (Fin n) (Fin n) (ZMod 2) := ((ΓB2 (dataBT Y)).1)ᵀ
    have hPA : P * ΦA X = X * S + P * C₂ := by
      have hPC1 : P * (ΓA1 (dataA X)).1 = 0 := mul_corrSubspace_eq_zero hP_rows (ΓA1 (dataA X)).2
      calc P * ΦA X = P * ((L * X * S + (ΓA1 (dataA X)).1) + C₂) := rfl
        _ = P * (L * X * S) + P * (ΓA1 (dataA X)).1 + P * C₂ := by simp [Matrix.mul_add]
        _ = (P * L) * (X * S) + P * C₂ := by rw [hPC1, add_zero]; simp [Matrix.mul_assoc]
        _ = X * S + P * C₂ := by rw [hPL, Matrix.one_mul]
    have hBQ : ΦB Y * Q = T * Y + D₂ * Q := by
      have hD1Q : ((ΓB1 (dataBT Y)).1)ᵀ * Q = 0 := by
        have h1 : QT * (ΓB1 (dataBT Y)).1 = 0 := mul_corrSubspace_eq_zero hQT_rows (ΓB1 (dataBT Y)).2
        calc ((ΓB1 (dataBT Y)).1)ᵀ * Q = (QT * (ΓB1 (dataBT Y)).1)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 0 := by rw [h1, Matrix.transpose_zero]
      calc ΦB Y * Q = (T * Y * R + ((ΓB1 (dataBT Y)).1)ᵀ + D₂) * Q := rfl
        _ = (T * Y * R) * Q + ((ΓB1 (dataBT Y)).1)ᵀ * Q + D₂ * Q := by simp [Matrix.add_mul]
        _ = (T * Y) * (R * Q) + D₂ * Q := by rw [hD1Q, add_zero]; simp [Matrix.mul_assoc]
        _ = T * Y + D₂ * Q := by rw [hRQ, Matrix.mul_one]
    have hSD2 : S * D₂ = 0 := by
      ext i j
      have hcol : (fun r => D₂ r j) ∈ V1B := (ΓB2 (dataBT Y)).2 j
      have hdot := hS_rows i (fun r => D₂ r j) (Submodule.mem_sup_right hcol)
      simpa [Matrix.mul_apply, dotProduct, mul_comm] using hdot
    have hC2T : C₂ * T = 0 := by
      ext i j
      have hrow : C₂ i ∈ V1A := (ΓA2 (dataA X)).2 i
      have hdot := hT_cols j (C₂ i) (Submodule.mem_sup_right hrow)
      simpa [Matrix.mul_apply, dotProduct] using hdot
    have hC2D2 : C₂ * D₂ = 0 := by
      ext i j
      have hrow : C₂ i ∈ V1A := (ΓA2 (dataA X)).2 i
      have hcol : (fun r => D₂ r j) ∈ V1B := (ΓB2 (dataBT Y)).2 j
      simpa [Matrix.mul_apply, dotProduct] using hV_orth (C₂ i) hrow (fun r => D₂ r j) hcol
    calc P * (ΦA X * ΦB Y) * Q = (P * ΦA X) * (ΦB Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * S + P * C₂) * (T * Y + D₂ * Q) := by rw [hPA, hBQ]
      _ = X * (S * T) * Y + X * (S * D₂) * Q + P * (C₂ * T) * Y + P * (C₂ * D₂) * Q := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = X * Y := by rw [hST, hSD2, hC2T, hC2D2]; simp

/-- **[HEADLINE A1 — Zero-Slack Square Polarized Step B (`k = n - ⌈√(2h)⌉`, Purely Over `𝔽₂`!)]:**
For EVERY `n, h : ℕ` (with ZERO side conditions!) and ANY subspace `V ≤ 𝔽₂^{n×n} × 𝔽₂^{n×n}`
of codimension `2n² - finrank V ≤ h`, setting **`k = n - ceilSqrt (2 * h)`**:
there exist linear maps `ΦA, ΦB : 𝔽₂^{k×k} →ₗ 𝔽₂^{n×n}`, `Λ : 𝔽₂^{n×n} →ₗ 𝔽₂^{n×n}`,
and `P ∈ 𝔽₂^{k×n}, Q ∈ 𝔽₂^{n×k}` such that:
1. `(ΦA X + Λ (ΦB Y), ΦB Y) ∈ V` for ALL `X, Y ∈ 𝔽₂^{k×k}`;
2. `P * (ΦA X * ΦB Y) * Q = X * Y` identically!
(Strictly halves the `h`-threshold from Track 8's `n - 2⌈√h⌉` to `n - ⌈√(2h)⌉`!) -/
theorem polarized_stepB_square_extraction_ceilSqrt2 {n h : ℕ}
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h) :
    let k := n - ceilSqrt (2 * h)
    ∃ (ΦA ΦB : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin k) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro k
  set M := ceilSqrt (2 * h)
  by_cases hMn : n ≤ M
  · -- Vacuous case k = 0!
    have hk0 : k = 0 := Nat.sub_eq_zero_of_le hMn
    refine ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem, fun X Y => ?_⟩
    ext i j; exact Fin.elim0 (finCongr hk0 i)
  · push Not at hMn
    by_cases hh0 : h = 0
    · -- Trivial case h = 0: V = ⊤, k = n!
      subst hh0
      have hk_eq : k = n := by simp [k, ceilSqrt_zero]
      have hV_top : V = ⊤ := by
        have h1 : Module.finrank (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) =
            n * n + n * n := by
          rw [Module.finrank_prod, (matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun]
        have h2 := Submodule.finrank_le V
        exact Submodule.eq_top_of_finrank_eq (by omega)
      let eMat : Matrix (Fin k) (Fin k) (ZMod 2) ≃ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
        { toFun := fun X i j => X ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
          invFun := fun X i j => X ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun X => by ext i j; rfl
          right_inv := fun X => by ext i j; rfl }
      let P : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
      let Q : Matrix (Fin n) (Fin k) (ZMod 2) := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
      refine ⟨eMat.toLinearMap, eMat.toLinearMap, 0, P, Q, fun _ _ => by rw [hV_top]; trivial, fun X Y => ?_⟩
      ext i j
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
      · have hQ1 : Q ⟨j.1, by omega⟩ j = 1 := by simp [Q]
        rw [hQ1, mul_one, Matrix.mul_apply]
        rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
        · have hP1 : P i ⟨i.1, by omega⟩ = 1 := by simp [P]
          rw [hP1, one_mul, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (finCongr hk_eq)]
          refine Finset.sum_congr rfl fun r _ => rfl
        · intro a _ ha
          have hne : i.1 ≠ a.1 := fun h => ha (Fin.ext h.symm)
          have hP0 : P i a = 0 := by simp [P, hne]
          rw [hP0, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        have hne : b.1 ≠ j.1 := fun h => hb (Fin.ext h)
        have hQ0 : Q b j = 0 := by simp [Q, hne]
        rw [hQ0, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · -- Main nontrivial case: h ≥ 1, M = ceilSqrt (2 * h) < n!
      have h2h_le : 2 * h ≤ M * M := le_ceilSqrt_sq (2 * h)
      have hM_pos : 0 < M := by
        by_contra h0; push Not at h0
        have hM0 : M = 0 := by omega
        rw [hM0] at h2h_le; omega
      obtain ⟨HA, HBT, Λ, hsum_dim, hVA, hVB⟩ := polarized_constraint_split V
      set hA := Module.finrank (ZMod 2) HA
      set hB := Module.finrank (ZMod 2) HBT
      have hhAB : hA + hB ≤ h := by omega
      -- Exact floor-division parameters: ZERO off-by-one slack!
      let bA := hA / M
      let bB := hB / M
      let a2A := bA
      let a2B := bB
      let a1A := M - bA
      let a1B := M - bB
      have h2b_le : 2 * (bA + bB) ≤ M := by
        have h1 : M * bA ≤ hA := Nat.mul_div_le hA M
        have h2 : M * bB ≤ hB := Nat.mul_div_le hB M
        have h3 : M * (2 * (bA + bB)) ≤ M * M := by
          calc M * (2 * (bA + bB)) = 2 * (M * bA + M * bB) := by ring
            _ ≤ 2 * (hA + hB) := Nat.mul_le_mul_left 2 (Nat.add_le_add h1 h2)
            _ ≤ 2 * h := Nat.mul_le_mul_left 2 hhAB
            _ ≤ M * M := h2h_le
        exact Nat.le_of_mul_le_mul_left h3 hM_pos
      have hbA_le : bA ≤ M := le_trans (Nat.le_add_right bA bB) (by omega)
      have hbB_le : bB ≤ M := le_trans (Nat.le_add_left bB bA) (by omega)
      have hA_bound : hA + 1 ≤ (a1A + a2A) * (bA + 1) := by
        have hsum : a1A + a2A = M := by omega
        rw [hsum]
        have hdiv : hA < M * (hA / M + 1) := by
          have := Nat.div_add_mod hA M
          have := Nat.mod_lt hA hM_pos
          nlinarith
        exact hdiv
      have hB_bound : hB + 1 ≤ (a1B + a2B) * (bB + 1) := by
        have hsum : a1B + a2B = M := by omega
        rw [hsum]
        have hdiv : hB < M * (hB / M + 1) := by
          have := Nat.div_add_mod hB M
          have := Nat.mod_lt hB hM_pos
          nlinarith
        exact hdiv
      obtain ⟨ΦA, ΦB, P, Q, h1, h2⟩ := polarized_stepB_rect_extraction (a1A := a1A) (a2A := a2A) (bA := bA)
        (a1B := a1B) (a2B := a2B) (bB := bB) (k₁ := k) (k₂ := k) (k₃ := k)
        V HA HBT Λ hVA hVB (by omega) (Or.inr hA_bound) (Or.inr hB_bound)
        (by omega) (by omega) (by omega)
      exact ⟨ΦA, ΦB, Λ, P, Q, h1, h2⟩

/-! ### 2.6 [HEADLINE A2] Upgraded Subspace-to-MM & `1/8 → 1/4` Degree-3 / Affine-Stepped Theorems -/

/-- **[HEADLINE A2 — Polarized Subspace-to-MM Tensor-Rank Reduction (`k = n - ⌈√(2h)⌉`)]:**
For ANY arbitrary-depth Boolean circuit `C` computing `f2MM n` over `𝔽₂`, if every wire of
`C.program` restricts to semantic Boolean degree `≤ 2` on a linear subspace `V ≤ 𝔽₂^{2n²}`
of codimension `≤ h`, then unconditionally:
$$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{n - \lceil\sqrt{2h}\rceil}\big) \;\le\; 2 \cdot C.\mathrm{mcSize}.$$
*(Doubles the codimension threshold over Track 8's `n - 2⌈√h⌉` purely over `𝔽₂` with zero log loss!)* -/
theorem track12_subspace_deg2_tensor_rank_le {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    f2MMTensorRank (n - ceilSqrt (2 * h)) ≤ 2 * C.mcSize := by
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.map (packMatPair n).symm.toLinearMap
  have hVmat_codim : (n * n + n * n) - Module.finrank (ZMod 2) Vmat ≤ h := by
    rwa [LinearEquiv.finrank_map_eq]
  let k := n - ceilSqrt (2 * h)
  obtain ⟨ΦA, ΦB, Λ, Pmat, Qmat, hMem, hExact⟩ :=
    polarized_stepB_square_extraction_ceilSqrt2 Vmat hVmat_codim
  -- Coupled linear embedding Φ(X, Y) = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V!
  let Φpair : (Matrix (Fin k) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin k) (ZMod 2)) →ₗ[ZMod 2]
      (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { toFun := fun p => (ΦA p.1 + Λ (ΦB p.2), ΦB p.2)
      map_add' := fun _ _ => by
        apply Prod.ext
        · simp [map_add]; abel
        · simp [map_add]
      map_smul' := fun _ _ => by apply Prod.ext <;> simp [map_smul, smul_add] }
  let Φ : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2) :=
    (packMatPair n).toLinearMap.comp (Φpair.comp (packMatRectPair k k k).symm.toLinearMap)
  have hΦ_mem : ∀ z : Fin (k * k + k * k) → ZMod 2, Φ z ∈ V := by
    intro z
    let p := (packMatRectPair k k k).symm z
    have hm : Φpair p ∈ Vmat := hMem p.1 p.2
    rcases hm with ⟨v, hv, hveq⟩
    have hEq : Φ z = v := by
      change packMatPair n (Φpair p) = v
      rw [← hveq]
      exact (packMatPair n).apply_symm_apply v
    rwa [hEq]
  -- Pull back circuit C along Φ and linearly project outputs via Pmat * (·) * Qmat
  let P' : MCProgram (k * k + k * k) C.mcSize := C.program.pullback Φ
  let outPulled : Fin n → Fin n → MCAffine (k * k + k * k + C.mcSize) :=
    fun a b => (C.outputs (matIdx a b)).pullback Φ
  let outProj : Fin (k * k) → MCAffine (k * k + k * k + C.mcSize) := fun idx =>
    let ij := (matRectIdxEquiv k k).symm idx
    { const := z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 (outPulled a b).const)
      mask := fun w => z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 ((outPulled a b).mask w)) }
  let C' : MCCircuit (k * k + k * k) (k * k) :=
    { mcSize := C.mcSize, program := P', outputs := outProj }
  -- Verify IsDegLeProgram 2 C'.program
  have hC'_deg2 : IsDegLeProgram 2 C'.program := by
    intro i
    by_cases hi : i.1 < k * k + k * k
    · have heq : C'.program.wireZ2 i = coordLin ⟨i.1, hi⟩ := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).1 ⟨i.1, hi⟩
        have hidx : Fin.castAdd C.mcSize ⟨i.1, hi⟩ = i := Fin.ext rfl
        rwa [hidx] at h
      rw [heq]; exact isDegLe_linear 2 (by omega) _
    · have hi_lt : i.1 < k * k + k * k + C.mcSize := i.isLt
      let j : Fin C.mcSize := ⟨i.1 - (k * k + k * k), by omega⟩
      let ΦV : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] V :=
        { toFun := fun z => ⟨Φ z, hΦ_mem z⟩
          map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul Φ _ _) }
      have heq : C'.program.wireZ2 i =
          fun z => (fun x : V => C.program.wireZ2 (Fin.natAdd (n * n + n * n) j) x.1) (ΦV z) := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).2 j
        have hidx : Fin.natAdd (k * k + k * k) j = i := Fin.ext (by simp [j]; omega)
        rw [← hidx]; exact h
      rw [heq]
      exact isDegLe_comp_linear ΦV (hdeg2 (Fin.natAdd (n * n + n * n) j))
  -- Compute C'.eval z (matRectIdx i j) = (X * Y + Pmat * (Λ (ΦB Y) * ΦB Y) * Qmat) i j!
  have hC'_eval : ∀ (z : Fin (k * k + k * k) → ZMod 2) (i j : Fin k),
      boolToZ2 (C'.eval (fun r => z2ToBool (z r)) (matRectIdx i j)) =
        let XY := (packMatRectPair k k k).symm z
        (XY.1 * XY.2) i j + (Pmat * (Λ (ΦB XY.2) * ΦB XY.2) * Qmat) i j := by
    intro z i j
    let zBool : Fin (k * k + k * k) → Bool := fun r => z2ToBool (z r)
    let XY := (packMatRectPair k k k).symm z
    have hΦz_pack : Φ z = packMatPair n (ΦA XY.1 + Λ (ΦB XY.2), ΦB XY.2) := rfl
    have hInOld : ∀ r : Fin (n * n + n * n),
        boolToZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.castAdd C.mcSize r)) = Φ z r :=
      fun r => mcProgram_input_wire_eq C.program r (Φ z)
    have hInNew : ∀ s : Fin (k * k + k * k),
        boolToZ2 (P'.allWires zBool (Fin.castAdd C.mcSize s)) = z s :=
      (mcProgram_pullback_wires Φ C.program z).1
    have hGate : ∀ j' : Fin C.mcSize,
        P'.allWires zBool (Fin.natAdd (k * k + k * k) j') =
        C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.natAdd (n * n + n * n) j') := by
      intro j'
      have hj := (mcProgram_pullback_wires Φ C.program z).2 j'
      unfold MCProgram.wireZ2 at hj
      simpa [z2ToBool_boolToZ2, zBool] using congrArg z2ToBool hj
    have hout_eval : ∀ a b : Fin n,
        (outPulled a b).evalZ2 (P'.allWires zBool) =
          ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) a b := by
      intro a b
      rw [mcAffine_pullback_evalZ2 Φ (C.outputs (matIdx a b)) z _ _ hInOld hInNew hGate]
      have hc := congrFun (hcomp (fun r' => z2ToBool (Φ z r'))) (matIdx a b)
      have hc2 : (C.outputs (matIdx a b)).evalZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r'))) =
          boolToZ2 (f2MM n (fun r' => z2ToBool (Φ z r')) (matIdx a b)) := by
        rw [← hc]; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
      rw [hc2, hΦz_pack, boolToZ2_f2MM_packMatPair]
    have hLHS : boolToZ2 (C'.eval zBool (matRectIdx i j)) =
        (Pmat * ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) * Qmat) i j := by
      change boolToZ2 ((outProj (matRectIdx i j)).eval (P'.allWires zBool)) = _
      have hij : (matRectIdxEquiv k k).symm (matRectIdx i j) = (i, j) := by simp [matRectIdx]
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, outProj, hij]
      have hswap :
          (∑ w : Fin (k * k + k * k + C.mcSize),
            (∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * boolToZ2 ((outPulled a b).mask w)) *
              boolToZ2 (P'.allWires zBool w)) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j *
            (∑ w : Fin (k * k + k * k + C.mcSize),
              boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by rw [mul_assoc]
      rw [hswap, ← Finset.sum_add_distrib]
      have hsum_eq :
          (∑ a : Fin n,
            ((∑ b : Fin n, Pmat i a * Qmat b j * boolToZ2 (outPulled a b).const) +
             (∑ b : Fin n, Pmat i a * Qmat b j *
               ∑ w, boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)))) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hout_eval a b]; unfold MCAffine.evalZ2; ring
      rw [hsum_eq]
      have hPQ : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
          (Pmat * M * Qmat) i j = ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * M a b := fun M => by
        rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hPQ]
    rw [hLHS, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hExact XY.1 XY.2]
  -- Apply perturbed polarized degree-2 bridge: the pure-Y term vanishes identically in polarForm!
  rw [f2MMTensorRank_eq_rect]
  refine deg2_mc_polarized_f2mmRect_tensor_rank_le C' hC'_deg2 fun i j a b c d => ?_
  unfold polarForm
  dsimp only
  rw [hC'_eval, hC'_eval, hC'_eval, hC'_eval]
  have h0 : (packMatRectPair k k k).symm 0 = (0, 0) := map_zero _
  have hA := packMatRectPair_symm_single_left (p := k) (k := k) (q := k) a b
  have hB := packMatRectPair_symm_single_right (p := k) (k := k) (q := k) c d
  have hAB : (packMatRectPair k k k).symm
      (Pi.single (Fin.castAdd (k * k) (matRectIdx a b)) 1 +
       Pi.single (Fin.natAdd (k * k) (matRectIdx c d)) 1) =
      (Matrix.single a b (1 : ZMod 2), Matrix.single c d (1 : ZMod 2)) := by
    rw [map_add, hA, hB]; ext <;> simp
  simp only [h0, hA, hB, hAB, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, map_zero, zero_add]
  -- Cancel g(Y) + g(Y) = 0 over ZMod 2!
  set gY := (Pmat * (Λ (ΦB (Matrix.single c d 1)) * ΦB (Matrix.single c d 1)) * Qmat) i j
  have hcancel : ((Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j + gY) +
      0 + gY + 0 = (Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j := by
    calc _ = (Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j + (gY + gY) := by ring
      _ = _ := by rw [zmod2_add_self, add_zero]
  rw [hcancel]
  -- Evaluate (Matrix.single a b 1 * Matrix.single c d 1) i j
  rw [Matrix.mul_apply]
  by_cases h : i = a ∧ b = c ∧ d = j
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro r _ hrb; simp [Matrix.single, hrb.symm]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.single, Matrix.of_apply]
    by_cases h1 : a = i ∧ b = r
    · by_cases h2 : c = r ∧ d = j
      · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ h
      · simp [h2]
    · simp [h1]

/-- **[HEADLINE A2' — Track 12 Degree-3 `MM_n` Theorem (`1/8 → 1/4` Doubling!)]:**
For EVERY `n : ℕ` and EVERY arbitrary-depth degree-`≤ 3` Boolean circuit `C` computing `f2MM n`
with `t = cubicSpanDim C.program`:
$$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{n - \lceil\sqrt{4 t}\rceil}\big) \;\le\; 2 \cdot C.\mathrm{mcSize}.$$
Under an external tensor-rank lower bound `R_{𝔽₂}(MM_k) ≥ k^{9/4}`, this gives the exact
finite consequence `t ≥ (1/4) * (max(0, n - 1 - (2m)^{4/9}))²` (with `m = C.mcSize`),
doubling Track 8's asymptotic cubic-wire lower bound from `liminf t/n² ≥ 1/8` to
**`liminf t/n² ≥ 1/4`** for every circuit family of size **`m = o(n^{9/4})`**
(in particular, all quadratic-size families)! -/
theorem track12_deg3_mc_f2mm_ge_half_tensor_rank {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDegLeProgram 3 C.program)
    (hcomp : C.computes (f2MM n)) :
    f2MMTensorRank (n - ceilSqrt (4 * cubicSpanDim C.program)) ≤ 2 * C.mcSize := by
  obtain ⟨V, hcodim, hdeg2⟩ := stepA_deg3_program_erasure C.program hdeg
  have h4 : 4 * cubicSpanDim C.program = 2 * (2 * cubicSpanDim C.program) := by ring
  rw [h4]
  exact track12_subspace_deg2_tensor_rank_le C hcomp V hcodim hdeg2

/-- External tensor-rank lower-bound plug-in wrapper for Track 12 (`1/4` threshold). -/
theorem track12_deg3_mc_f2mm_of_tensor_rank_lb {n R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDegLeProgram 3 C.program)
    (hcomp : C.computes (f2MM n))
    (hR : R ≤ f2MMTensorRank (n - ceilSqrt (4 * cubicSpanDim C.program))) :
    R ≤ 2 * C.mcSize :=
  le_trans hR (track12_deg3_mc_f2mm_ge_half_tensor_rank C hdeg hcomp)

/-- Expose the existing affine-stepped erasure witness for reuse by sharper
polarized extraction theorems. -/
theorem track12_affine_stepped_erasure {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (haff : IsAffineSteppedAbove3 C.program) :
    ∃ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2),
      (n * n + n * n) - Module.finrank (ZMod 2) V ≤ 2 * degQuotDim C.program 2 ∧
      ∀ i : Fin (n * n + n * n + C.mcSize),
        IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1) := by
  let N := n * n + n * n
  obtain ⟨V₂, _, hV₂_codim, hV₂_deg2⟩ :=
    guitar_harmonics_peel_one_level C.program 2 2 (by omega) ⊤
      (fun V g hg _ hmin _ => by
        by_cases hdeg3 : IsDegLe 3 (C.program.wireZ2 ⟨N + g, by omega⟩)
        · obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul C.program g hg
          let u : V → ZMod 2 := fun x =>
            boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          let v : V → ZMod 2 := fun x =>
            boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          have hu2 : IsDegLe 2 u := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have hv2 : IsDegLe 2 v := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have huv_eq : (fun x : V => u x * v x) = fun x : V => C.program.wireZ2 ⟨N + g, by omega⟩ x.1 :=
            funext fun x => (hgate x.1).symm
          have huv3 : IsDegLe 3 (fun x : V => u x * v x) := by
            rw [huv_eq]; exact isDegLe_comp_linear V.subtype hdeg3
          let dV := Module.finrank (ZMod 2) V
          let eV : V ≃ₗ[ZMod 2] (Fin dV → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
          obtain ⟨μ₁, μ₂, hcut⟩ := stepA_single_cubic_two_cuts
            (u := fun z => u (eV.symm z)) (v := fun z => v (eV.symm z))
            (isDegLe_comp_linear eV.symm.toLinearMap (f := u) hu2)
            (isDegLe_comp_linear eV.symm.toLinearMap (f := v) hv2)
            (isDegLe_comp_linear eV.symm.toLinearMap (f := fun x : V => u x * v x) huv3)
          let L₁' := μ₁.comp eV.toLinearMap
          let L₂' := μ₂.comp eV.toLinearMap
          let K := LinearMap.ker L₁' ⊓ LinearMap.ker L₂'
          let V₁ := K.map V.subtype
          have hV₁_le : V₁ ≤ V := Submodule.map_subtype_le V K
          refine ⟨V₁, hV₁_le, ?_, ?_⟩
          · let π₂ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
              { toFun := fun x i => if i = 0 then L₁' x else L₂' x
                map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
                map_smul' := fun _ _ => by
                  funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
            have hker : LinearMap.ker π₂ = K := by
              ext x; simp only [LinearMap.mem_ker, K, Submodule.mem_inf]
              constructor
              · intro hx; exact ⟨by simpa [π₂] using congrFun hx 0, by simpa [π₂] using congrFun hx 1⟩
              · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [π₂, h1, h2]
            have hrn := LinearMap.finrank_range_add_finrank_ker π₂
            have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
              have hle := Submodule.finrank_le (LinearMap.range π₂); simpa [Module.finrank_fin_fun] using hle
            have hV₁_dim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) K :=
              Submodule.finrank_map_subtype_eq V K
            rw [hker] at hrn; omega
          · let toK : V₁ →ₗ[ZMod 2] ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
              { toFun := fun x =>
                  let hx : ⟨x.1, hV₁_le x.2⟩ ∈ K := by
                    rcases x.2 with ⟨y, hy, hyx⟩
                    have : y = ⟨x.1, hV₁_le x.2⟩ := Subtype.ext hyx; rwa [← this]
                  ⟨eV ⟨x.1, hV₁_le x.2⟩, hx.1, hx.2⟩
                map_add' := fun x₁ x₂ => Subtype.ext (by
                  change eV (Submodule.inclusion hV₁_le (x₁ + x₂)) =
                    eV (Submodule.inclusion hV₁_le x₁) + eV (Submodule.inclusion hV₁_le x₂)
                  rw [map_add, map_add])
                map_smul' := fun c x => Subtype.ext (by
                  change eV (Submodule.inclusion hV₁_le (c • x)) =
                    c • eV (Submodule.inclusion hV₁_le x)
                  rw [map_smul, map_smul]) }
            have heq : (fun x : V₁ => C.program.wireZ2 ⟨N + g, by omega⟩ x.1) =
                fun x => (fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) =>
                  u (eV.symm z.1) * v (eV.symm z.1)) (toK x) := by
              funext x
              have h1 := congrFun huv_eq ⟨x.1, hV₁_le x.2⟩
              dsimp only [toK, LinearMap.coe_mk, AddHom.coe_mk]
              rw [LinearEquiv.symm_apply_apply]; exact h1.symm
            rw [heq]
            exact isDegLe_comp_linear
              (f := fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (eV.symm z.1) * v (eV.symm z.1))
              toK hcut
        · obtain ⟨L₁, L₂, hgate, haff_or⟩ := haff g hg hdeg3
          let u : V → ZMod 2 := fun x =>
            boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          let v : V → ZMod 2 := fun x =>
            boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          have hu2 : IsDegLe 2 u := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have hv2 : IsDegLe 2 v := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have cut_from_affine : ∀ (f_aff f_other : V → ZMod 2),
              IsDegLe 1 f_aff → IsDegLe 2 f_other →
              (∀ x : V, C.program.wireZ2 ⟨N + g, by omega⟩ x.1 = f_aff x * f_other x) →
              ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
                V₁ ≤ V ∧ Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ 2 ∧
                IsDegLe 2 (fun x : V₁ => C.program.wireZ2 ⟨N + g, by omega⟩ x.1) := by
            intro f_aff f_other hfa hfo hprod
            obtain ⟨L, c0, hLc⟩ := isDegLe_one_iff_polarForm_zero hfa
            let V₁ := (LinearMap.ker L).map V.subtype
            have hV₁_le : V₁ ≤ V := Submodule.map_subtype_le V (LinearMap.ker L)
            refine ⟨V₁, hV₁_le, ?_, ?_⟩
            · have hrn := LinearMap.finrank_range_add_finrank_ker L
              have hr : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
                have hle := Submodule.finrank_le (LinearMap.range L); simpa [Module.finrank_self] using hle
              rw [Submodule.finrank_map_subtype_eq V _]; omega
            · have heq : (fun x : V₁ => C.program.wireZ2 ⟨N + g, by omega⟩ x.1) =
                  fun x => c0 * f_other (Submodule.inclusion hV₁_le x) := by
                funext x
                have hmem : (Submodule.inclusion hV₁_le x) ∈ LinearMap.ker L := by
                  rcases x.2 with ⟨y, hy, hyx⟩
                  have : y = Submodule.inclusion hV₁_le x := Subtype.ext hyx; rwa [← this]
                have hL0 : L (Submodule.inclusion hV₁_le x) = 0 := hmem
                have hval : (Submodule.inclusion hV₁_le x).1 = x.1 := rfl
                rw [← hval, hprod _, hLc _, hL0, zero_add]
              rw [heq]; exact isDegLe_smul c0 (isDegLe_comp_linear (Submodule.inclusion hV₁_le) hfo)
          rcases haff_or with hu1 | hv1
          · exact cut_from_affine u v
              (isDegLe_comp_linear V.subtype
                (f := fun x : Fin N → ZMod 2 => boolToZ2 L₁.const +
                  ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x) hu1)
              hv2 (fun x => hgate x.1)
          · exact cut_from_affine v u
              (isDegLe_comp_linear V.subtype
                (f := fun x : Fin N → ZMod 2 => boolToZ2 L₂.const +
                  ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x) hv1)
              hu2 (fun x => by rw [hgate x.1, mul_comm]))
  rw [finrank_top, Module.finrank_fin_fun, degQuotDimOn_top] at hV₂_codim
  exact ⟨V₂, hV₂_codim, hV₂_deg2⟩

/-- **[HEADLINE A2'' — Upgraded Unbounded-Degree Affine-Stepped `MM_n` Theorem (`1/8 → 1/4`!)]:**
Doubles Track 8's unbounded affine-stepped theorem from `n - 2⌈√(2 t_{≥3})⌉` to `n - ⌈√(4 t_{≥3})⌉`! -/
theorem track12_affine_stepped_unbounded_tensor_rank_le {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (haff : IsAffineSteppedAbove3 C.program)
    (hcomp : C.computes (f2MM n)) :
    f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  obtain ⟨V₂, hV₂_codim, hV₂_deg2⟩ := track12_affine_stepped_erasure C haff
  have h4 : 4 * degQuotDim C.program 2 = 2 * (2 * degQuotDim C.program 2) := by ring
  rw [h4]
  exact track12_subspace_deg2_tensor_rank_le C hcomp V₂ hV₂_codim hV₂_deg2

/-! ## Section 3: [FRONTIER A WALLS] Exact Sharp Non-Vanishing Walls: Product-Form (`h = n²/2`) vs Polarized (`h = n²`) -/

/-- Helper dimension bound: if `A * B = 0` for all `A ∈ VA` and `B ∈ VB`, then `dim VA + dim VB ≤ n²`. -/
lemma mat_mul_zero_finrank_sum_le {n : ℕ}
    (VA VB : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hzero : ∀ A ∈ VA, ∀ B ∈ VB, A * B = 0) :
    Module.finrank (ZMod 2) VA + Module.finrank (ZMod 2) VB ≤ n * n := by
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) { v : Fin n → ZMod 2 | ∃ B ∈ VB, ∃ j : Fin n, v = fun r => B r j }
  have hVB_le : VB ≤ corrSubspace W := by
    intro B hB j; exact Submodule.subset_span ⟨B, hB, j, rfl⟩
  have hVA_le : VA ≤ dataSubspace (vecPerp W) := by
    intro A hA i w hw
    rw [Submodule.mem_span] at hw
    -- Show every generator of W is orthogonal to A i
    let P : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := { u | dotProduct u (A i) = 0 }
        zero_mem' := by simp [dotProduct]
        add_mem' := fun {u₁ u₂} h1 h2 => by
          change dotProduct (u₁ + u₂) (A i) = 0; rw [add_dotProduct, h1, h2, add_zero]
        smul_mem' := fun c {u} h => by
          change dotProduct (c • u) (A i) = 0; rw [smul_dotProduct, h, smul_zero] }
    exact hw P (by
      rintro _ ⟨B, hB, j, rfl⟩
      change dotProduct (fun r => B r j) (A i) = 0
      rw [dotProduct_comm]
      have hAB := congrFun (congrFun (hzero A hA B hB) i) j
      simpa [Matrix.mul_apply, dotProduct] using hAB)
  -- Compute finrank (corrSubspace W) = n * dim W and finrank (dataSubspace (vecPerp W)) = n * dim (vecPerp W)
  have hcorr_dim : Module.finrank (ZMod 2) (corrSubspace W) = n * Module.finrank (ZMod 2) W := by
    let e : corrSubspace W ≃ₗ[ZMod 2] (Fin n → W) :=
      { toFun := fun C j => ⟨fun i => C.1 i j, C.2 j⟩
        invFun := fun f => ⟨fun i j => (f j).1 i, fun j => (f j).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdata_dim : Module.finrank (ZMod 2) (dataSubspace (vecPerp W)) =
      n * Module.finrank (ZMod 2) (vecPerp W) := by
    let e : dataSubspace (vecPerp W) ≃ₗ[ZMod 2] (Fin n → vecPerp W) :=
      { toFun := fun A i => ⟨A.1 i, A.2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hp := finrank_vecPerp_add W
  have h1 := Submodule.finrank_mono hVA_le
  have h2 := Submodule.finrank_mono hVB_le
  rw [hdata_dim] at h1; rw [hcorr_dim] at h2
  calc Module.finrank (ZMod 2) VA + Module.finrank (ZMod 2) VB
      ≤ n * Module.finrank (ZMod 2) (vecPerp W) + n * Module.finrank (ZMod 2) W := Nat.add_le_add h1 h2
    _ = n * (Module.finrank (ZMod 2) (vecPerp W) + Module.finrank (ZMod 2) W) := (mul_add _ _ _).symm
    _ = n * n := by rw [hp]

/-- Explicit codimension-`n²/2` coupled subspace `V_prod(m) = { (A, B) | A_{:, ≥ m} = B_{< m, :}ᵀ }`
for `n = 2m`. -/
def prodWallSubspace (m : ℕ) :
    Submodule (ZMod 2) (Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) ×
      Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)) where
  carrier := { p | ∀ (i : Fin (2 * m)) (j : Fin m),
    p.1 i ⟨m + j.1, by omega⟩ = p.2 ⟨j.1, by omega⟩ i }
  zero_mem' _ _ := rfl
  add_mem' h1 h2 i j := by simp [h1 i j, h2 i j]
  smul_mem' c _ h i j := by simp [h i j]

/-- **[FRONTIER A WALL 1 — Exact Sharp Product-Form Annihilation Wall at `h = n²/2`] & Polarized Separation:**
For every `m ≥ 1` (`n = 2m`), the explicit subspace `V = prodWallSubspace m`:
1. Has exact codimension `2 * m * m = n² / 2`;
2. Forces **EVERY** product-form pair `(A, 0) ∈ V, (0, B) ∈ V` (hence every product-form
   embedding `(ΦA X, ΦB Y) ∈ V`) to satisfy **`A * B = 0` identically** (not even `MM_1` survives!);
3. **YET** admits an explicit **polarized coupled embedding** `(ΦA X + Λ(ΦB Y), ΦB Y) ∈ V`
   extracting exact rectangular **`MM_{2m, m, 2m}`** (and square `MM_m`)! -/
theorem product_form_annihilation_wall_and_polarized_separation (m : ℕ) :
    let n := 2 * m
    (n * n + n * n) - Module.finrank (ZMod 2) (prodWallSubspace m) = 2 * m * m ∧
    (∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      (A, 0) ∈ prodWallSubspace m → (0, B) ∈ prodWallSubspace m → A * B = 0) ∧
    (∃ (ΦA : Matrix (Fin n) (Fin m) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
       (ΦB : Matrix (Fin m) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
       (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ prodWallSubspace m) ∧
      (∀ X Y, (ΦA X + Λ (ΦB Y)) * ΦB Y = X * Y)) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · -- Exact codimension 2*m*m via surjective constraint map ψ : Mat × Mat →ₗ (Fin n × Fin m → 𝔽₂)
    let ψ : (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) →ₗ[ZMod 2]
        (Fin n × Fin m → ZMod 2) :=
      { toFun := fun p ij => p.1 ij.1 ⟨m + ij.2.1, by omega⟩ + p.2 ⟨ij.2.1, by omega⟩ ij.1
        map_add' := fun _ _ => by funext ij; simp; ring
        map_smul' := fun _ _ => by funext ij; simp [mul_add] }
    have hker : LinearMap.ker ψ = prodWallSubspace m := by
      ext p; simp only [LinearMap.mem_ker, prodWallSubspace, Submodule.mem_mk]
      constructor
      · intro h i j
        have hij := congrFun h (i, j)
        change p.1 i ⟨m + j.1, by omega⟩ + p.2 ⟨j.1, by omega⟩ i = 0 at hij
        calc p.1 i ⟨m + j.1, by omega⟩
            = p.1 i ⟨m + j.1, by omega⟩ + (p.2 ⟨j.1, by omega⟩ i + p.2 ⟨j.1, by omega⟩ i) := by
                rw [zmod2_add_self, add_zero]
          _ = (p.1 i ⟨m + j.1, by omega⟩ + p.2 ⟨j.1, by omega⟩ i) + p.2 ⟨j.1, by omega⟩ i := by ring
          _ = p.2 ⟨j.1, by omega⟩ i := by rw [hij, zero_add]
      · intro h; funext ⟨i, j⟩; change p.1 i ⟨m + j.1, by omega⟩ + p.2 ⟨j.1, by omega⟩ i = 0
        rw [h i j, zmod2_add_self]
    have hsurj : Function.Surjective ψ := by
      intro f
      refine ⟨(Matrix.of fun i c => if h : m ≤ c.1 then f (i, ⟨c.1 - m, by omega⟩) else 0, 0), ?_⟩
      funext ⟨i, j⟩
      change (if h : m ≤ m + j.1 then f (i, ⟨m + j.1 - m, by omega⟩) else 0) + 0 = f (i, j)
      have hm : m ≤ m + j.1 := Nat.le_add_right m j.1
      simp only [hm, ↓reduceDIte, add_zero]
      exact congrArg f (Prod.ext rfl (Fin.ext (Nat.add_sub_cancel_left m j.1)))
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fintype_fun_eq_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Module.finrank_prod, (matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun] at hrn
    have hmul : n * m = 2 * m * m := by change (2 * m) * m = 2 * m * m; rfl
    rw [← hrn, hmul, Nat.add_sub_cancel]
  · -- Product-form annihilation: A_{:, ≥ m} = 0 and B_{< m, :} = 0 ⟹ A * B = 0!
    intro A B hA hB
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r.1 < m
    · have h0 := hB j ⟨r.1, hr⟩
      have heq : (⟨r.1, by omega⟩ : Fin n) = r := Fin.ext rfl
      rw [heq] at h0
      have hBr : B r j = 0 := h0.symm
      rw [hBr, mul_zero]
    · have h0 := hA i ⟨r.1 - m, by omega⟩
      have heq : (⟨m + (r.1 - m), by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
      rw [heq] at h0
      change A i r = 0 at h0
      rw [h0, zero_mul]
  · -- Polarized coupled embedding extracts exact MM_{n, m, n}: A = [X | Yᵀ], B = [Y; 0]!
    let ΦA : Matrix (Fin n) (Fin m) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
      { toFun := fun X => Matrix.of fun i c => if h : c.1 < m then X i ⟨c.1, h⟩ else 0
        map_add' := fun X₁ X₂ => by ext i c; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
        map_smul' := fun s X => by ext i c; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    let ΦB : Matrix (Fin m) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
      { toFun := fun Y => Matrix.of fun r j => if h : r.1 < m then Y ⟨r.1, h⟩ j else 0
        map_add' := fun Y₁ Y₂ => by ext r j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
        map_smul' := fun s Y => by ext r j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    let Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
      { toFun := fun B => Matrix.of fun i c => if h : m ≤ c.1 then B ⟨c.1 - m, by omega⟩ i else 0
        map_add' := fun B₁ B₂ => by ext i c; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
        map_smul' := fun s B => by ext i c; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    refine ⟨ΦA, ΦB, Λ, fun X Y i j => ?_, fun X Y => ?_⟩
    · have hnot : ¬ m + j.1 < m := by omega
      have hge : m ≤ m + j.1 := Nat.le_add_right m j.1
      change (if h : m + j.1 < m then X i ⟨m + j.1, h⟩ else 0) +
        (if h : m ≤ m + j.1 then ΦB Y ⟨m + j.1 - m, by omega⟩ i else 0) = ΦB Y ⟨j.1, by omega⟩ i
      simp only [hnot, hge, ↓reduceDIte, zero_add]
      exact congrFun (congrArg (ΦB Y) (Fin.ext (Nat.add_sub_cancel_left m j.1))) i
    · ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hsplit : (∑ r : Fin n, (ΦA X + Λ (ΦB Y)) i r * ΦB Y r j) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 < m),
            if h : r.1 < m then X i ⟨r.1, h⟩ * Y ⟨r.1, h⟩ j else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r : Fin n => r.1 < m)]
        have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < m),
            (ΦA X + Λ (ΦB Y)) i r * ΦB Y r j = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hnr : ¬ r.1 < m := (Finset.mem_filter.mp hr).2
            change _ * (if h : r.1 < m then Y ⟨r.1, h⟩ j else 0) = 0
            simp [hnr]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r.1 < m := (Finset.mem_filter.mp hr).2
        have hnge : ¬ m ≤ r.1 := by omega
        change ((if h : r.1 < m then X i ⟨r.1, h⟩ else 0) +
          (if h : m ≤ r.1 then ΦB Y ⟨r.1 - m, by omega⟩ i else 0)) *
          (if h : r.1 < m then Y ⟨r.1, h⟩ j else 0) = _
        simp [hrm, hnge]
      rw [hsplit]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        refine Finset.sum_nbij (fun r : Fin n => if h : r.1 < m then ⟨r.1, h⟩ else ⟨0, hm_pos⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
          simp only [h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro a _
          refine ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, ?_⟩
          simp [a.isLt]
        · intro r hr
          have hrm := (Finset.mem_filter.mp hr).2
          simp [hrm]

/-- **Sharp Matching Converse (`h < n²/2` Product-Form Non-Vanishing):**
For EVERY subspace `V ≤ 𝔽₂^{n×n} × 𝔽₂^{n×n}` of codimension `h` with `2 * h < n * n`,
there exist `(A, 0) ∈ V` and `(0, B) ∈ V` with `A * B ≠ 0`!
Together with `product_form_annihilation_wall_and_polarized_separation`, this proves
`h = n²/2` is the **EXACT** sharp threshold for product-form annihilation! -/
theorem product_form_nonzero_below_half_nsq {n h : ℕ}
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hlt : 2 * h < n * n) :
    ∃ A B : Matrix (Fin n) (Fin n) (ZMod 2), (A, 0) ∈ V ∧ (0, B) ∈ V ∧ A * B ≠ 0 := by
  let VA : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { A | (A, 0) ∈ V }, zero_mem' := V.zero_mem
      add_mem' := fun h1 h2 => by simpa using V.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using V.smul_mem c h }
  let VB : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { B | (0, B) ∈ V }, zero_mem' := V.zero_mem
      add_mem' := fun h1 h2 => by simpa using V.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using V.smul_mem c h }
  -- Both VA and VB have codimension ≤ h in 𝔽₂^{n×n}
  have hVA_dim : n * n ≤ Module.finrank (ZMod 2) VA + h := by
    let πB : V →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
      (LinearMap.snd (ZMod 2) _ _).comp V.subtype
    have hker : Module.finrank (ZMod 2) VA = Module.finrank (ZMod 2) (LinearMap.ker πB) := by
      let e : VA ≃ₗ[ZMod 2] LinearMap.ker πB :=
        { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
          invFun := fun x => ⟨x.1.1.1, by
            have h0 : x.1.1.2 = 0 := x.2
            have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
            rwa [h0] at hx⟩
          map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
          map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
          left_inv := fun _ => rfl
          right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; apply Prod.ext; rfl; exact x.2.symm }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker πB
    have hrg : Module.finrank (ZMod 2) (LinearMap.range πB) ≤ n * n := by
      have h1 := Submodule.finrank_le (LinearMap.range πB)
      rwa [(matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun] at h1
    omega
  have hVB_dim : n * n ≤ Module.finrank (ZMod 2) VB + h := by
    let πA : V →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
      (LinearMap.fst (ZMod 2) _ _).comp V.subtype
    have hker : Module.finrank (ZMod 2) VB = Module.finrank (ZMod 2) (LinearMap.ker πA) := by
      let e : VB ≃ₗ[ZMod 2] LinearMap.ker πA :=
        { toFun := fun B => ⟨⟨(0, B.1), B.2⟩, rfl⟩
          invFun := fun x => ⟨x.1.1.2, by
            have h0 : x.1.1.1 = 0 := x.2
            have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
            rwa [h0] at hx⟩
          map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
          map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
          left_inv := fun _ => rfl
          right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; apply Prod.ext; exact x.2.symm; rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker πA
    have hrg : Module.finrank (ZMod 2) (LinearMap.range πA) ≤ n * n := by
      have h1 := Submodule.finrank_le (LinearMap.range πA)
      rwa [(matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun] at h1
    omega
  by_contra hall; push Not at hall
  have hle := mat_mul_zero_finrank_sum_le VA VB (fun A hA B hB => hall A B hA hB)
  omega

/-- **[FRONTIER A WALL 2 — Exact Sharp Polarized Annihilation Threshold at `h = n²`]:**
The polarized bilinear map `T_V((A₁, B₁), (A₂, B₂)) = A₁ * B₂ + A₂ * B₁` on `V × V`:
1. Is **ALWAYS NONZERO** whenever `codim V < n²` (in fact `∃ (A, 0) ∈ V, (A', B) ∈ V` with `A * B ≠ 0`!);
2. Vanishes **IDENTICALLY** on an explicit codimension-`n²` subspace `V = { (0, B) }`. -/
theorem polarized_annihilation_threshold_exact (n : ℕ) :
    (∀ (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2))),
      (n * n + n * n) - Module.finrank (ZMod 2) V < n * n →
      ∃ p q : Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2),
        p ∈ V ∧ q ∈ V ∧ p.1 * q.2 + q.1 * p.2 ≠ 0) ∧
    (∃ (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2))),
      (n * n + n * n) - Module.finrank (ZMod 2) V = n * n ∧
      ∀ p ∈ V, ∀ q ∈ V, p.1 * q.2 + q.1 * p.2 = 0) := by
  constructor
  · intro V hlt
    obtain ⟨HA, HBT, Λ, hsum, hVA, hVB⟩ := polarized_constraint_split V
    let VA := matPerp HA
    let VB : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
      { carrier := { B | Bᵀ ∈ matPerp HBT }
        zero_mem' := by simp [(matPerp HBT).zero_mem]
        add_mem' := fun {B₁ B₂} h1 h2 => by
          change (B₁ + B₂)ᵀ ∈ matPerp HBT; rw [Matrix.transpose_add]; exact (matPerp HBT).add_mem h1 h2
        smul_mem' := fun c {B} h => by
          change (c • B)ᵀ ∈ matPerp HBT; rw [Matrix.transpose_smul]; exact (matPerp HBT).smul_mem c h }
    have hVB_dim : Module.finrank (ZMod 2) VB = Module.finrank (ZMod 2) (matPerp HBT) := by
      let e : VB ≃ₗ[ZMod 2] matPerp HBT :=
        { toFun := fun B => ⟨B.1ᵀ, B.2⟩
          invFun := fun M => ⟨M.1ᵀ, by change (M.1ᵀ)ᵀ ∈ matPerp HBT; rw [Matrix.transpose_transpose]; exact M.2⟩
          map_add' := fun _ _ => Subtype.ext (Matrix.transpose_add _ _)
          map_smul' := fun _ _ => Subtype.ext (Matrix.transpose_smul _ _)
          left_inv := fun _ => Subtype.ext (Matrix.transpose_transpose _)
          right_inv := fun _ => Subtype.ext (Matrix.transpose_transpose _) }
      exact e.finrank_eq
    have hpA := finrank_matPerp_add HA
    have hpB := finrank_matPerp_add HBT
    have hVA_eq : Module.finrank (ZMod 2) VA = Module.finrank (ZMod 2) (matPerp HA) := rfl
    have hex : ∃ A ∈ VA, ∃ B ∈ VB, A * B ≠ 0 := by
      by_contra hall; push Not at hall
      have hle := mat_mul_zero_finrank_sum_le VA VB hall
      omega
    rcases hex with ⟨A, hA, B, hB, hAB⟩
    refine ⟨(A, 0), (Λ B, B), hVA A hA, hVB B hB, ?_⟩
    simpa using hAB
  · -- Explicit codim-n² subspace V = { (0, B) }
    let V0 : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
      LinearMap.ker (LinearMap.fst (ZMod 2) _ _)
    refine ⟨V0, ?_, fun p hp q hq => by
      have hp0 : p.1 = 0 := hp; have hq0 : q.1 = 0 := hq; simp [hp0, hq0]⟩
    have hdim : Module.finrank (ZMod 2) V0 = n * n := by
      let e : V0 ≃ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
        { toFun := fun x => x.1.2
          invFun := fun B => ⟨(0, B), rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, (matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun]
    omega

/-!
================================================================================
SECTION 4: [FRONTIER B ADVANCE] — Structured Degree-4 Peeling on `MM_n`
================================================================================

Breaching the Track 8 Degree-4 Fence along TWO orthogonal structural axes:

1. **Regime 1 (Bounded-Symplectic-Rank Arbitrary-Depth Peeling):**
   Any quadratic Boolean function `f : E → 𝔽₂` of Dickson symplectic half-rank `≤ r`
   (`f(x) = ∑_{i < r} ℓ_i(x) m_i(x) + α(x) + c`) becomes constant on a linear subspace of
   codimension `≤ r + 1`. Using the two-level quotient-dimension potential
   `Φ(V) = 2 * degQuotDimOn P 2 V + (r - 1) * degQuotDimOn P 3 V` (for `r ≥ 1`), EVERY
   arbitrary-depth circuit whose gates exceeding degree `3` have at least one operand of
   symplectic half-rank `≤ r` collapses to degree `≤ 2` in at most
   `h ≤ 2 * t_{≥3} + (r - 1) * t_{≥4}` linear cuts!
   - Combined with Frontier A's Polarized Step B:
     `f2MMTensorRank (n - ceilSqrt (4 * t_{≥3} + 2 * (r - 1) * t_{≥4})) ≤ 2 * C.mcSize`.
   - At `r = 1` (factorizable-up-to-affine quartics), `(r - 1) = 0`: **ZERO penalty** over
     degree-3 circuits (`k = n - ceilSqrt (4 * t_{≥3})`, retaining the `1/4` threshold!).

2. **Regime 2 (Matrix-Aware Block-Submatrix Pullback — Beating Generic Cuts by `Θ(n)`):**
   Restricting `(A, B)` to `blockMatSubspace RA WA WB CB` (killing row/column subspaces of
   dimensions `dim RA, dim WA, dim WB, dim CB`) preserves an EXACT `MM_k` circuit of the same
   `mcSize` for any `k ≤ min(n - dim RA, n - dim WA - dim WB, n - dim CB)`, wiping out
   arbitrarily many arbitrary-degree, arbitrary-rank wires supported on those blocks and
   composing directly with Regime 1 + Polarized Step B.
   We formalize an explicit `Θ(n)` separation witness (`row_localized_quartic_separation`):
   a single row-localized separated quartic of symplectic half-rank `s * m` resists EVERY
   generic affine subspace of codimension `< s * m`, yet zeroing `s` rows of `A` kills it
   identically while preserving exact `MM_{2m - s}`!
-/

/-- A Boolean function `f : E → 𝔽₂` has **symplectic half-rank `≤ r`** (Dickson symplectic
rank `≤ 2r`) if it is a sum of at most `r` products of linear functionals plus an affine
function: `f(x) = (∑ i : Fin r, ℓ i x * m i x) + α x + c`. -/
def HasSympHalfRankLe (r : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) : Prop :=
  ∃ (ℓ m : Fin r → E →ₗ[ZMod 2] ZMod 2) (α : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
    ∀ x : E, f x = (∑ i : Fin r, ℓ i x * m i x) + α x + c

lemma HasSympHalfRankLe.isDegLe_two {r : ℕ} {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : HasSympHalfRankLe r f) : IsDegLe 2 f := by
  rcases hf with ⟨ℓ, m, α, c, hEq⟩
  have hfun : f = (fun x => ∑ i : Fin r, ℓ i x * m i x) + (fun x => α x) + (fun _ => c) := by
    funext x; exact hEq x
  rw [hfun]
  refine isDegLe_add (isDegLe_add ?_ (isDegLe_linear 2 (by omega) α)) (isDegLe_const 2 c)
  exact isDegLe_sum Finset.univ _ fun i _ =>
    isDegLe_mul (isDegLe_linear 1 le_rfl (ℓ i)) (isDegLe_linear 1 le_rfl (m i))

lemma HasSympHalfRankLe.comp_linear {r : ℕ} {E E' : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup E'] [Module (ZMod 2) E']
    (T : E' →ₗ[ZMod 2] E) {f : E → ZMod 2} (hf : HasSympHalfRankLe r f) :
    HasSympHalfRankLe r (fun x => f (T x)) := by
  rcases hf with ⟨ℓ, m, α, c, hEq⟩
  exact ⟨fun i => (ℓ i).comp T, fun i => (m i).comp T, α.comp T, c, fun x => hEq (T x)⟩

lemma HasSympHalfRankLe.mono {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] {f : E → ZMod 2} (hf : HasSympHalfRankLe r₁ f) :
    HasSympHalfRankLe r₂ f := by
  rcases hf with ⟨ℓ, m, α, c, hEq⟩
  refine ⟨fun i => if h : i.1 < r₁ then ℓ ⟨i.1, h⟩ else 0,
          fun i => if h : i.1 < r₁ then m ⟨i.1, h⟩ else 0, α, c, fun x => ?_⟩
  rw [hEq x]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin r₂ => j.1 < r₁)]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin r₂ => ¬ j.1 < r₁),
      (if h : j.1 < r₁ then ℓ ⟨j.1, h⟩ else 0) x * (if h : j.1 < r₁ then m ⟨j.1, h⟩ else 0) x) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hnot : ¬ j.1 < r₁ := (Finset.mem_filter.mp hj).2
      simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i _ => (⟨i.1, lt_of_lt_of_le i.isLt hle⟩ : Fin r₂))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by simp [i.isLt])

/-- **Equivalence Direction 1 (Symplectic Normal Form ⇒ `HasSympHalfRankLe r`):**
Every quadratic `f : 𝔽₂^N → 𝔽₂` whose `symplectic_linear_basis` normal form has half-rank `r' ≤ r`
satisfies `HasSympHalfRankLe r f`. -/
lemma hasSympHalfRankLe_of_symp_normal_form {N r' r : ℕ} (hr' : 2 * r' ≤ N) (hle : r' ≤ r)
    (Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (α : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2)
    {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : ∀ y, f (Φ y) = sympQuad N r' hr' y + α y + c) :
    HasSympHalfRankLe r f := by
  have h1 : HasSympHalfRankLe r' f := by
    refine ⟨fun i => (coordLin ⟨2 * i.1, by omega⟩).comp Φ.symm.toLinearMap,
            fun i => (coordLin ⟨2 * i.1 + 1, by omega⟩).comp Φ.symm.toLinearMap,
            α.comp Φ.symm.toLinearMap, c, fun x => ?_⟩
    have hx := hf (Φ.symm x)
    rw [Φ.apply_symm_apply] at hx
    exact hx
  exact h1.mono hle

/-- **Equivalence Direction 2 (`HasSympHalfRankLe r` ⇒ Radical Codimension `≤ 2r`):**
For any `f` with `HasSympHalfRankLe r f`, there exists a subspace `R ≤ E` of codimension `≤ 2r`
lying inside the symplectic radical of `polarForm f` (`∀ x ∈ R, ∀ y, polarForm f x y = 0`). -/
lemma hasSympHalfRankLe_polarForm_radical_codim_le {r : ℕ} {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {f : E → ZMod 2} (hf : HasSympHalfRankLe r f) :
    ∃ R : Submodule (ZMod 2) E,
      Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) R ≤ 2 * r ∧
      ∀ x ∈ R, ∀ y : E, polarForm f x y = 0 := by
  rcases hf with ⟨ℓ, m, α, c, hEq⟩
  let π : E →ₗ[ZMod 2] (Fin r × Fin 2 → ZMod 2) :=
    { toFun := fun x p => if p.2 = 0 then ℓ p.1 x else m p.1 x
      map_add' := fun x₁ x₂ => by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun s x => by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker π
    have hrg : Module.finrank (ZMod 2) (LinearMap.range π) ≤ 2 * r := by
      have h1 := Submodule.finrank_le (LinearMap.range π)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    omega
  · intro x hx y
    have hfun : f = (fun z => ∑ i : Fin r, ℓ i z * m i z) + (fun z => α z) + (fun _ => c) := by
      funext z; exact hEq z
    rw [hfun, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const, add_zero, add_zero,
        polarForm_sum_fn]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [polarForm_mul_linear]
    have hℓ0 : ℓ i x = 0 := by simpa [π] using congrFun (LinearMap.mem_ker.mp hx) (i, 0)
    have hm0 : m i x = 0 := by simpa [π] using congrFun (LinearMap.mem_ker.mp hx) (i, 1)
    rw [hℓ0, hm0]; ring

/-- **Core Rank-`r` Constant-Restriction Lemma (`≤ r + 1` Linear Cuts):**
Any quadratic Boolean function `f : E → 𝔽₂` with `HasSympHalfRankLe r f` becomes CONSTANT
on a linear subspace `K ≤ E` of codimension `≤ r + 1`. -/
lemma hasSympHalfRankLe_const_on_codim_le {r : ℕ} {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {f : E → ZMod 2} (hf : HasSympHalfRankLe r f) :
    ∃ (K : Submodule (ZMod 2) E) (c : ZMod 2),
      Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) K ≤ r + 1 ∧
      ∀ x ∈ K, f x = c := by
  rcases hf with ⟨ℓ, m, α, c, hEq⟩
  let π : E →ₗ[ZMod 2] (Fin (r + 1) → ZMod 2) :=
    { toFun := fun x i => if h : i.1 < r then ℓ ⟨i.1, h⟩ x else α x
      map_add' := fun x₁ x₂ => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun s x => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  refine ⟨LinearMap.ker π, c, ?_, ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker π
    have hrg : Module.finrank (ZMod 2) (LinearMap.range π) ≤ r + 1 := by
      have h1 := Submodule.finrank_le (LinearMap.range π)
      rwa [Module.finrank_fin_fun] at h1
    omega
  · intro x hx
    rw [hEq x]
    have hα0 : α x = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp hx) ⟨r, Nat.lt_succ_self r⟩
      simpa [π] using h
    have hsum0 : ∑ i : Fin r, ℓ i x * m i x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hℓ0 : ℓ i x = 0 := by
        have h := congrFun (LinearMap.mem_ker.mp hx) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
        simpa [π, i.isLt] using h
      rw [hℓ0, zero_mul]
    rw [hsum0, hα0, zero_add, zero_add]

/-- A product `u * v` of two degree-`≤ 2` functions where `u` has symplectic half-rank `≤ r`
drops to `IsDegLe 2` on a linear subspace `K ≤ E` of codimension `≤ r + 1`. -/
lemma single_bounded_rank_quartic_drop_to_deg2 {r : ℕ} {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {u v : E → ZMod 2} (hu : HasSympHalfRankLe r u) (hv : IsDegLe 2 v) :
    ∃ K : Submodule (ZMod 2) E,
      Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) K ≤ r + 1 ∧
      IsDegLe 2 (fun x : K => u x.1 * v x.1) := by
  obtain ⟨K, c, hcodim, hc⟩ := hasSympHalfRankLe_const_on_codim_le hu
  refine ⟨K, hcodim, ?_⟩
  have heq : (fun x : K => u x.1 * v x.1) = fun x : K => c * v (K.subtype x) := by
    funext x; rw [hc x.1 x.2]; rfl
  rw [heq]
  exact isDegLe_smul c (isDegLe_comp_linear K.subtype hv)

/-- **Two-Level Potential Peeling Lemma (Arbitrary Depth, Unbounded Degree, `r ≥ 1`):**
For ANY starting subspace `V₀ ≤ 𝔽₂^N`, if on every `V ≤ V₀` the first non-degree-`2` wire `N + g`
drops to degree `≤ 2` in `≤ 2` cuts whenever it is `IsDegLe 3` on `V`, and in `≤ r + 1` cuts
whenever it is `¬ IsDegLe 3` on `V`, then ALL wires of `P` drop to `IsDegLe 2` on a subspace
`V ≤ V₀` of relative codimension at most
`2 * degQuotDimOn P 2 V₀ + (r - 1) * degQuotDimOn P 3 V₀`! -/
theorem potential_peel_deg2_deg3 {N m r : ℕ} (P : MCProgram N m) (hr : 1 ≤ r)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hstep3 : ∀ (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (g : ℕ) (hg : g < m),
      V ≤ V₀ →
      (∀ k < N + g, ∀ hk : k < N + m, IsDegLe 2 (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1)) →
      ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) →
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) →
      ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
        V₁ ≤ V ∧ Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ 2 ∧
        IsDegLe 2 (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1))
    (hstep4 : ∀ (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (g : ℕ) (hg : g < m),
      V ≤ V₀ →
      (∀ k < N + g, ∀ hk : k < N + m, IsDegLe 2 (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1)) →
      ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) →
      ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
        V₁ ≤ V ∧ Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ r + 1 ∧
        IsDegLe 2 (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1)) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      V ≤ V₀ ∧
      Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V ≤
        2 * degQuotDimOn P 2 V₀ + (r - 1) * degQuotDimOn P 3 V₀ ∧
      ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1) := by
  have hgen : ∀ (Φ : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      V ≤ V₀ →
      2 * degQuotDimOn P 2 V + (r - 1) * degQuotDimOn P 3 V ≤ Φ →
      ∃ V' : Submodule (ZMod 2) (Fin N → ZMod 2),
        V' ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V' ≤ Φ ∧
        ∀ i : Fin (N + m), IsDegLe 2 (fun x : V' => P.wireZ2 i x.1) := by
    intro Φ
    induction Φ using Nat.strong_induction_on with
    | ind Φ ih =>
      intro V hV_le hΦ_le
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1)
      · exact ⟨V, le_rfl, by omega, hall⟩
      · classical
        have hex : ∃ k : ℕ, ∃ hk : k < N + m, ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := by
          push Not at hall
          rcases hall with ⟨i, hi⟩
          exact ⟨i.1, i.isLt, hi⟩
        let k₀ := Nat.find hex
        have hk₀_spec := Nat.find_spec hex
        rcases hk₀_spec with ⟨hk₀_lt, hk₀_not⟩
        have hk₀_min : ∀ k < k₀, ∀ hk : k < N + m,
            IsDegLe 2 (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := by
          intro k hlt hk
          by_contra hnot
          exact Nat.find_min hex hlt ⟨hk, hnot⟩
        have hk₀_ge_N : N ≤ k₀ := by
          by_contra hlt; push Not at hlt
          have hlin : IsDegLe 2 (fun x : V => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) := by
            have heq : (fun x : V => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                fun x : V => (coordLin ⟨k₀, hlt⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨k₀, hlt⟩ x.1
            rw [heq]; exact isDegLe_linear 2 (by omega) _
          exact hk₀_not hlin
        let g := k₀ - N
        have hg_lt : g < m := by omega
        have hNg : (⟨N + g, by omega⟩ : Fin (N + m)) = ⟨k₀, hk₀_lt⟩ := Fin.ext (by dsimp only [g]; omega)
        have hnot2_g : ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by rwa [hNg]
        have hmin_g : ∀ k < N + g, ∀ hk : k < N + m,
            IsDegLe 2 (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := fun k hlt hk => hk₀_min k (by omega) hk
        by_cases hdeg3_g : IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1)
        · obtain ⟨V₁, hV₁_le, hV₁_codim, hV₁_yes⟩ := hstep3 V g hg_lt hV_le hmin_g hnot2_g hdeg3_g
          have hdrop2 := degQuotDimOn_strict_drop P 2 hV₁_le ⟨N + g, by omega⟩ hnot2_g hV₁_yes
          have hmono3 := degQuotDimOn_le_of_le P 3 hV₁_le
          have hΦ1_lt : 2 * degQuotDimOn P 2 V₁ + (r - 1) * degQuotDimOn P 3 V₁ + 2 ≤ Φ := by
            have hmul : (r - 1) * degQuotDimOn P 3 V₁ ≤ (r - 1) * degQuotDimOn P 3 V :=
              Nat.mul_le_mul_left _ hmono3
            omega
          obtain ⟨V₂, hV₂_le, hV₂_codim, hV₂_deg⟩ :=
            ih (Φ - 2) (by omega) V₁ (le_trans hV₁_le hV_le) (by omega)
          have hd1 : Module.finrank (ZMod 2) V₁ ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
          have hd2 : Module.finrank (ZMod 2) V₂ ≤ Module.finrank (ZMod 2) V₁ := Submodule.finrank_mono hV₂_le
          exact ⟨V₂, le_trans hV₂_le hV₁_le, by omega, hV₂_deg⟩
        · obtain ⟨V₁, hV₁_le, hV₁_codim, hV₁_yes⟩ := hstep4 V g hg_lt hV_le hmin_g hdeg3_g
          have hdrop2 := degQuotDimOn_strict_drop P 2 hV₁_le ⟨N + g, by omega⟩ hnot2_g hV₁_yes
          have hV₁_yes3 : IsDegLe 3 (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1) :=
            isDegLe_mono (by omega) hV₁_yes
          have hdrop3 := degQuotDimOn_strict_drop P 3 hV₁_le ⟨N + g, by omega⟩ hdeg3_g hV₁_yes3
          have hΦ1_lt : 2 * degQuotDimOn P 2 V₁ + (r - 1) * degQuotDimOn P 3 V₁ + (r + 1) ≤ Φ := by
            have hmul : (r - 1) * (degQuotDimOn P 3 V₁ + 1) ≤ (r - 1) * degQuotDimOn P 3 V :=
              Nat.mul_le_mul_left _ hdrop3
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          obtain ⟨V₂, hV₂_le, hV₂_codim, hV₂_deg⟩ :=
            ih (Φ - (r + 1)) (by omega) V₁ (le_trans hV₁_le hV_le) (by omega)
          have hd1 : Module.finrank (ZMod 2) V₁ ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
          have hd2 : Module.finrank (ZMod 2) V₂ ≤ Module.finrank (ZMod 2) V₁ := Submodule.finrank_mono hV₂_le
          exact ⟨V₂, le_trans hV₂_le hV₁_le, by omega, hV₂_deg⟩
  exact hgen (2 * degQuotDimOn P 2 V₀ + (r - 1) * degQuotDimOn P 3 V₀) V₀ le_rfl le_rfl

/-- An `MCProgram` is **symplectic-rank-`≤ r` bounded above degree `3`** if every gate wire
exceeding degree `3` is computed as a product of two prior affine combinations `L₁ * L₂` where
at least one operand has symplectic half-rank `≤ r` (while all degree-`≤ 3` gates remain
completely unrestricted!). Notice `r = 0` recovers `IsAffineSteppedAbove3`, while `r = 1`
covers ALL circuits whose quartic/higher-degree gates have at least one rank-`≤ 1`
(factorizable-up-to-affine) quadratic operand! -/
def IsRankBoundedAbove3 (r : ℕ) {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (HasSympHalfRankLe r (fun x : Fin N → ZMod 2 =>
          boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       HasSympHalfRankLe r (fun x : Fin N → ZMod 2 =>
          boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- Helper lemma: on any subspace `V ≤ 𝔽₂^N` where all wires `< N + g` are `IsDegLe 2` and
wire `N + g` is `IsDegLe 3`, Step A drops wire `N + g` to `IsDegLe 2` in at most `2` linear cuts. -/
private lemma deg3_peel_step_on_subspace {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (g : ℕ) (hg : g < m)
    (hmin : ∀ k < N + g, ∀ hk : k < N + m, IsDegLe 2 (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1))
    (hdeg3 : IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1)) :
    ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
      V₁ ≤ V ∧ Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ 2 ∧
      IsDegLe 2 (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
  obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g hg
  let u : V → ZMod 2 := fun x =>
    boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
  let v : V → ZMod 2 := fun x =>
    boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
  have hu2 : IsDegLe 2 u := isDegLe_add (isDegLe_const 2 _)
    (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
  have hv2 : IsDegLe 2 v := isDegLe_add (isDegLe_const 2 _)
    (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
  have huv_eq : (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => u x * v x :=
    funext fun x => hgate x.1
  have huv3 : IsDegLe 3 (fun x : V => u x * v x) := huv_eq ▸ hdeg3
  let dV := Module.finrank (ZMod 2) V
  let eV : V ≃ₗ[ZMod 2] (Fin dV → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
  obtain ⟨μ₁, μ₂, hcut⟩ := stepA_single_cubic_two_cuts
    (u := fun z => u (eV.symm z)) (v := fun z => v (eV.symm z))
    (isDegLe_comp_linear eV.symm.toLinearMap (f := u) hu2)
    (isDegLe_comp_linear eV.symm.toLinearMap (f := v) hv2)
    (isDegLe_comp_linear eV.symm.toLinearMap (f := fun x : V => u x * v x) huv3)
  let K : Submodule (ZMod 2) V :=
    (LinearMap.ker (μ₁.comp eV.toLinearMap)) ⊓ (LinearMap.ker (μ₂.comp eV.toLinearMap))
  let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := K.map V.subtype
  have hV₁_le : V₁ ≤ V := Submodule.map_subtype_le V K
  refine ⟨V₁, hV₁_le, ?_, ?_⟩
  · let π₂ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      { toFun := fun x i => if i = 0 then μ₁ (eV x) else μ₂ (eV x)
        map_add' := fun x₁ x₂ => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    have hker : LinearMap.ker π₂ = K := by
      ext x; simp only [LinearMap.mem_ker, K, Submodule.mem_inf]
      constructor
      · intro hx; exact ⟨by simpa [π₂] using congrFun hx 0, by simpa [π₂] using congrFun hx 1⟩
      · rintro ⟨h1, h2⟩; funext i; fin_cases i
        · simpa [π₂] using h1
        · simpa [π₂] using h2
    have hrn := LinearMap.finrank_range_add_finrank_ker π₂
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
      have hle := Submodule.finrank_le (LinearMap.range π₂); simpa [Module.finrank_fin_fun] using hle
    have hV₁_dim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) K :=
      Submodule.finrank_map_subtype_eq V K
    rw [hker] at hrn; omega
  · let toK : V₁ →ₗ[ZMod 2] ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
      { toFun := fun x =>
          let hx : ⟨x.1, hV₁_le x.2⟩ ∈ K := by
            rcases x.2 with ⟨y, hy, hyx⟩
            have : y = ⟨x.1, hV₁_le x.2⟩ := Subtype.ext hyx; rwa [← this]
          ⟨eV ⟨x.1, hV₁_le x.2⟩, hx.1, hx.2⟩
        map_add' := fun x₁ x₂ => Subtype.ext (by
          change eV (Submodule.inclusion hV₁_le (x₁ + x₂)) =
            eV (Submodule.inclusion hV₁_le x₁) + eV (Submodule.inclusion hV₁_le x₂)
          rw [map_add, map_add])
        map_smul' := fun c x => Subtype.ext (by
          change eV (Submodule.inclusion hV₁_le (c • x)) =
            c • eV (Submodule.inclusion hV₁_le x)
          rw [map_smul, map_smul]) }
    have heq : (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1) =
        fun x => (fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) =>
          u (eV.symm z.1) * v (eV.symm z.1)) (toK x) := by
      funext x
      have h1 := congrFun huv_eq ⟨x.1, hV₁_le x.2⟩
      dsimp only [toK, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.symm_apply_apply]; exact h1
    rw [heq]
    exact isDegLe_comp_linear
      (f := fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (eV.symm z.1) * v (eV.symm z.1))
      toK hcut

/-- **Rank-Parameterized Arbitrary-Depth Degree-4 Peeling Theorem:**
For EVERY `r ≥ 1` and EVERY `MCProgram N m` satisfying `IsRankBoundedAbove3 r P`, there exists
a linear subspace `V ≤ 𝔽₂^N` of codimension at most
`2 * degQuotDim P 2 + (r - 1) * degQuotDim P 3`
on which EVERY wire of `P` collapses to `IsDegLe 2`. -/
theorem track12_bounded_rank_deg4_peeling {N m r : ℕ} (hr : 1 ≤ r)
    (P : MCProgram N m) (hrk : IsRankBoundedAbove3 r P) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      N - Module.finrank (ZMod 2) V ≤ 2 * degQuotDim P 2 + (r - 1) * degQuotDim P 3 ∧
      ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1) := by
  obtain ⟨V, _, hcodim_top, hdeg2⟩ :=
    potential_peel_deg2_deg3 P hr (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))
      (fun V g hg _ hmin _ hdeg3 => deg3_peel_step_on_subspace P V g hg hmin hdeg3)
      (fun V g hg _ hmin hnot3V => by
        have hnot3_global : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) := fun h3 =>
          hnot3V (isDegLe_comp_linear V.subtype h3)
        obtain ⟨L₁, L₂, hgate, hrk_or⟩ := hrk g hg hnot3_global
        let u : V → ZMod 2 := fun x =>
          boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
        let v : V → ZMod 2 := fun x =>
          boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
        have hu2 : IsDegLe 2 u := isDegLe_add (isDegLe_const 2 _)
          (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
        have hv2 : IsDegLe 2 v := isDegLe_add (isDegLe_const 2 _)
          (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
        have cut_from_rk : ∀ (f_rk f_other : V → ZMod 2),
            HasSympHalfRankLe r f_rk → IsDegLe 2 f_other →
            (∀ x : V, P.wireZ2 ⟨N + g, by omega⟩ x.1 = f_rk x * f_other x) →
            ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
              V₁ ≤ V ∧ Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ r + 1 ∧
              IsDegLe 2 (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
          intro f_rk f_other hfr hfo hprod
          obtain ⟨K, c, hK_codim, hc⟩ := hasSympHalfRankLe_const_on_codim_le hfr
          let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := K.map V.subtype
          have hV₁_le : V₁ ≤ V := Submodule.map_subtype_le V K
          refine ⟨V₁, hV₁_le, ?_, ?_⟩
          · rw [Submodule.finrank_map_subtype_eq V K]; exact hK_codim
          · have heq : (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1) =
                fun x : V₁ => c * f_other (Submodule.inclusion hV₁_le x) := by
              funext x
              rw [hprod ⟨x.1, hV₁_le x.2⟩]
              have hxK : (⟨x.1, hV₁_le x.2⟩ : V) ∈ K := by
                rcases x.2 with ⟨y, hy, hyx⟩
                have : y = ⟨x.1, hV₁_le x.2⟩ := Subtype.ext hyx; rwa [← this]
              rw [hc _ hxK]; rfl
            rw [heq]
            exact isDegLe_smul c (isDegLe_comp_linear (Submodule.inclusion hV₁_le) hfo)
        rcases hrk_or with h1 | h2
        · exact cut_from_rk u v (h1.comp_linear V.subtype) hv2 (fun x => hgate x.1)
        · exact cut_from_rk v u (h2.comp_linear V.subtype) hu2 (fun x => by rw [hgate x.1, mul_comm]))
  rw [finrank_top, Module.finrank_fin_fun, degQuotDimOn_top, degQuotDimOn_top] at hcodim_top
  exact ⟨V, hcodim_top, hdeg2⟩

/-- **[HEADLINE FRONTIER B ADVANCE 1 — Rank-Parameterized Degree-4 `MM_n` Compression]:**
For EVERY `r ≥ 1` and EVERY multiplicative-complexity circuit `C` computing `MM_n` over `𝔽₂`
whose gates exceeding degree `3` have at least one operand of symplectic half-rank `≤ r`:
`f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2 + 2 * (r - 1) * degQuotDim C.program 3)) ≤ 2 * C.mcSize`. -/
theorem track12_bounded_rank_deg4_tensor_rank_le {n r : ℕ} (hr : 1 ≤ r)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hrk : IsRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2 + 2 * (r - 1) * degQuotDim C.program 3)) ≤
      2 * C.mcSize := by
  obtain ⟨V, hcodim, hdeg2⟩ := track12_bounded_rank_deg4_peeling hr C.program hrk
  have h := track12_subspace_deg2_tensor_rank_le C hcomp V hcodim hdeg2
  have heq : 2 * (2 * degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3) =
      4 * degQuotDim C.program 2 + 2 * (r - 1) * degQuotDim C.program 3 := by ring
  rwa [heq] at h

/-- **[HEADLINE FRONTIER B COROLLARY (`r = 1`) — Zero Penalty for Rank-1 Quartics]:**
If every gate exceeding degree `3` has at least one factorizable-up-to-affine (`r ≤ 1`)
quadratic operand, the circuit satisfies the **EXACT SAME** `1/4`-threshold bound as a degree-3
circuit: `f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2)) ≤ 2 * C.mcSize`! -/
theorem track12_rank1_quartic_same_as_deg3_tensor_rank_le {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hrk : IsRankBoundedAbove3 1 C.program) :
    f2MMTensorRank (n - ceilSqrt (4 * degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  have h := track12_bounded_rank_deg4_tensor_rank_le (le_refl 1) C hcomp hrk
  simpa using h

/-! ### Regime 2: Matrix-Aware Block-Submatrix Pullback (Beating Generic Cuts by `Θ(n)`) -/

/-- Matrix-aware block subspace killing row/column subspaces `RA, WA` of `A` and `WB, CB` of `B`:
`(A, B) ∈ blockMatSubspace RA WA WB CB` iff `Aᵀ *ᵥ u = 0` (`u ∈ RA`), `A *ᵥ w = 0` (`w ∈ WA`),
`Bᵀ *ᵥ w = 0` (`w ∈ WB`), and `B *ᵥ v = 0` (`v ∈ CB`). -/
def blockMatSubspace {n : ℕ}
    (RA WA WB CB : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { p |
    (∀ u ∈ RA, p.1ᵀ.mulVec u = 0) ∧
    (∀ w ∈ WA, p.1.mulVec w = 0) ∧
    (∀ w ∈ WB, p.2ᵀ.mulVec w = 0) ∧
    (∀ v ∈ CB, p.2.mulVec v = 0) }
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq => by
    refine ⟨fun u hu => ?_, fun w hw => ?_, fun w hw => ?_, fun v hv => ?_⟩
    · change (p.1 + q.1)ᵀ.mulVec u = 0
      rw [Matrix.transpose_add, Matrix.add_mulVec, hp.1 u hu, hq.1 u hu, add_zero]
    · change (p.1 + q.1).mulVec w = 0
      rw [Matrix.add_mulVec, hp.2.1 w hw, hq.2.1 w hw, add_zero]
    · change (p.2 + q.2)ᵀ.mulVec w = 0
      rw [Matrix.transpose_add, Matrix.add_mulVec, hp.2.2.1 w hw, hq.2.2.1 w hw, add_zero]
    · change (p.2 + q.2).mulVec v = 0
      rw [Matrix.add_mulVec, hp.2.2.2 v hv, hq.2.2.2 v hv, add_zero]
  smul_mem' := fun c {p} hp => by
    refine ⟨fun u hu => ?_, fun w hw => ?_, fun w hw => ?_, fun v hv => ?_⟩
    · change (c • p.1)ᵀ.mulVec u = 0
      rw [Matrix.transpose_smul, Matrix.smul_mulVec, hp.1 u hu, smul_zero]
    · change (c • p.1).mulVec w = 0
      rw [Matrix.smul_mulVec, hp.2.1 w hw, smul_zero]
    · change (c • p.2)ᵀ.mulVec w = 0
      rw [Matrix.transpose_smul, Matrix.smul_mulVec, hp.2.2.1 w hw, smul_zero]
    · change (c • p.2).mulVec v = 0
      rw [Matrix.smul_mulVec, hp.2.2.2 v hv, smul_zero]

/-- **[HEADLINE FRONTIER B ADVANCE 2 — Matrix-Aware Block Submatrix Pullback]:**
For ANY `MM_n` circuit `C`, ANY four killer subspaces `RA, WA, WB, CB ≤ 𝔽₂^n`, and ANY `k` with
`k + dim RA ≤ n`, `k + dim WA + dim WB ≤ n`, `k + dim CB ≤ n`:
there exists a linear embedding `Φ : 𝔽₂^{2k²} →ₗ 𝔽₂^{2n²}` landing INSIDE
`blockMatSubspace RA WA WB CB` AND a pulled-back circuit `C'` computing **EXACT `f2MM k`** with
`C'.mcSize = C.mcSize` and `C'.program = C.program.pullback Φ`!
Every wire of `C` supported on the killed row/column blocks vanishes identically in `C'` with
zero multiplicative overhead. -/
theorem track12_matrix_block_pullback_mm {n k : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (RA WA WB CB : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hRA : k + Module.finrank (ZMod 2) RA ≤ n)
    (hW : k + Module.finrank (ZMod 2) WA + Module.finrank (ZMod 2) WB ≤ n)
    (hCB : k + Module.finrank (ZMod 2) CB ≤ n) :
    ∃ (Φ : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2))
      (outProj : Fin (k * k) → MCAffine (k * k + k * k + C.mcSize)),
      (∀ z, (packMatPair n).symm (Φ z) ∈ blockMatSubspace RA WA WB CB) ∧
      (MCCircuit.mk C.mcSize (C.program.pullback Φ) outProj).computes (f2MM k) := by
  obtain ⟨PA, LA, hPA_rows, hPALA⟩ := exists_outer_proj_right_inv_gen (k := k) RA hRA
  obtain ⟨S, T, hS_rows, hT_cols, hST⟩ := exists_inner_dual_lists_gen (k := k) WA WB hW
  obtain ⟨RB, QB, hRB_rows, hRBQB⟩ := exists_outer_proj_right_inv_gen (k := k) CB hCB
  let L : Matrix (Fin n) (Fin k) (ZMod 2) := PAᵀ
  let Pmat : Matrix (Fin k) (Fin n) (ZMod 2) := LAᵀ
  have hPL : Pmat * L = 1 := by
    change LAᵀ * PAᵀ = 1
    rw [← Matrix.transpose_mul, hPALA, Matrix.transpose_one]
  let Φpair : (Matrix (Fin k) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin k) (ZMod 2)) →ₗ[ZMod 2]
      (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { toFun := fun p => (L * p.1 * S, T * p.2 * RB)
      map_add' := fun p q => by
        apply Prod.ext <;> simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c p => by
        apply Prod.ext <;> simp [Matrix.mul_smul, Matrix.smul_mul] }
  let Φ : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2) :=
    (packMatPair n).toLinearMap.comp (Φpair.comp (packMatPair k).symm.toLinearMap)
  have hmem : ∀ z, (packMatPair n).symm (Φ z) ∈ blockMatSubspace RA WA WB CB := by
    intro z
    have hsymm : (packMatPair n).symm (Φ z) = Φpair ((packMatPair k).symm z) :=
      (packMatPair n).symm_apply_apply _
    rw [hsymm]
    set X := ((packMatPair k).symm z).1
    set Y := ((packMatPair k).symm z).2
    refine ⟨fun u hu => ?_, fun w hw => ?_, fun w hw => ?_, fun v hv => ?_⟩
    · -- (L * X * S)ᵀ *ᵥ u = Sᵀ *ᵥ Xᵀ *ᵥ (PA *ᵥ u) = 0 since rows of PA ∈ vecPerp RA
      change (L * X * S)ᵀ.mulVec u = 0
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hLTu : Lᵀ.mulVec u = 0 := by
        funext a
        change dotProduct (PA a) u = 0
        rw [dotProduct_comm]; exact hPA_rows a u hu
      rw [hLTu, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · -- (L * X * S) *ᵥ w = L *ᵥ X *ᵥ (S *ᵥ w) = 0
      change (L * X * S).mulVec w = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hSw : S.mulVec w = 0 := by
        funext a
        change dotProduct (S a) w = 0
        rw [dotProduct_comm]; exact hS_rows a w hw
      rw [hSw, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · -- (T * Y * RB)ᵀ *ᵥ w = RBᵀ *ᵥ Yᵀ *ᵥ (Tᵀ *ᵥ w) = 0
      change (T * Y * RB)ᵀ.mulVec w = 0
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hTTw : Tᵀ.mulVec w = 0 := by
        funext a
        change dotProduct (fun r => T r a) w = 0
        rw [dotProduct_comm]; exact hT_cols a w hw
      rw [hTTw, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · -- (T * Y * RB) *ᵥ v = T *ᵥ Y *ᵥ (RB *ᵥ v) = 0
      change (T * Y * RB).mulVec v = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hRBv : RB.mulVec v = 0 := by
        funext a
        change dotProduct (RB a) v = 0
        rw [dotProduct_comm]; exact hRB_rows a v hv
      rw [hRBv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  let outPulled : Fin n → Fin n → MCAffine (k * k + k * k + C.mcSize) :=
    fun a b => (C.outputs (matIdx a b)).pullback Φ
  let outProj : Fin (k * k) → MCAffine (k * k + k * k + C.mcSize) := fun idx =>
    let ij := (matIdxEquiv k).symm idx
    { const := z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * QB b ij.2 * boolToZ2 (outPulled a b).const)
      mask := fun w => z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * QB b ij.2 * boolToZ2 ((outPulled a b).mask w)) }
  let C' : MCCircuit (k * k + k * k) (k * k) :=
    { mcSize := C.mcSize
      program := C.program.pullback Φ
      outputs := outProj }
  refine ⟨Φ, outProj, hmem, ?_⟩
  intro x
  funext idx
  let ij := (matIdxEquiv k).symm idx
  let z : Fin (k * k + k * k) → ZMod 2 := fun r => boolToZ2 (x r)
  let X := ((packMatPair k).symm z).1
  let Y := ((packMatPair k).symm z).2
  have hx_eq : x = fun r => z2ToBool (z r) := funext fun r => (z2ToBool_boolToZ2 (x r)).symm
  have hbij : ∀ a b : Bool, boolToZ2 a = boolToZ2 b → a = b := by decide
  apply hbij
  let P' : MCProgram (k * k + k * k) C.mcSize := C.program.pullback Φ
  have hΦz_pack : Φ z = packMatPair n (L * X * S, T * Y * RB) := rfl
  have hInOld : ∀ r : Fin (n * n + n * n),
      boolToZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.castAdd C.mcSize r)) = Φ z r :=
    fun r => mcProgram_input_wire_eq C.program r (Φ z)
  have hInNew : ∀ s : Fin (k * k + k * k),
      boolToZ2 (P'.allWires x (Fin.castAdd C.mcSize s)) = z s := by
    rw [hx_eq]; exact (mcProgram_pullback_wires Φ C.program z).1
  have hGate : ∀ j' : Fin C.mcSize,
      P'.allWires x (Fin.natAdd (k * k + k * k) j') =
      C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.natAdd (n * n + n * n) j') := by
    intro j'
    have hj := (mcProgram_pullback_wires Φ C.program z).2 j'
    unfold MCProgram.wireZ2 at hj
    have hj' := congrArg z2ToBool hj
    simp only [z2ToBool_boolToZ2] at hj'
    rw [hx_eq]; exact hj'
  have hout_eval : ∀ a b : Fin n,
      (outPulled a b).evalZ2 (P'.allWires x) = ((L * X * S) * (T * Y * RB)) a b := by
    intro a b
    rw [mcAffine_pullback_evalZ2 Φ (C.outputs (matIdx a b)) z _ _ hInOld hInNew hGate]
    have hc := congrFun (hcomp (fun r' => z2ToBool (Φ z r'))) (matIdx a b)
    have hc2 : (C.outputs (matIdx a b)).evalZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r'))) =
        boolToZ2 (f2MM n (fun r' => z2ToBool (Φ z r')) (matIdx a b)) := by
      rw [← hc]; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
    rw [hc2, hΦz_pack, boolToZ2_f2MM_packMatPair]
  have hLHS : boolToZ2 (C'.eval x idx) =
      (Pmat * ((L * X * S) * (T * Y * RB)) * QB) ij.1 ij.2 := by
    change boolToZ2 ((outProj idx).eval (P'.allWires x)) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, outProj]
    have hswap :
        (∑ w : Fin (k * k + k * k + C.mcSize),
          (∑ a : Fin n, ∑ b : Fin n, Pmat ij.1 a * QB b ij.2 * boolToZ2 ((outPulled a b).mask w)) *
            boolToZ2 (P'.allWires x w)) =
        ∑ a : Fin n, ∑ b : Fin n, Pmat ij.1 a * QB b ij.2 *
          (∑ w : Fin (k * k + k * k + C.mcSize),
            boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires x w)) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by rw [mul_assoc]
    rw [hswap, ← Finset.sum_add_distrib]
    have hsum_eq :
        (∑ a : Fin n,
          ((∑ b : Fin n, Pmat ij.1 a * QB b ij.2 * boolToZ2 (outPulled a b).const) +
           (∑ b : Fin n, Pmat ij.1 a * QB b ij.2 *
             ∑ w, boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires x w)))) =
        ∑ a : Fin n, ∑ b : Fin n, Pmat ij.1 a * QB b ij.2 * ((L * X * S) * (T * Y * RB)) a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_add, ← hout_eval a b]; rfl
    rw [hsum_eq]
    set M := (L * X * S) * (T * Y * RB)
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [mul_assoc, mul_comm (QB a ij.2), ← mul_assoc]
  rw [hLHS]
  have hExact : Pmat * ((L * X * S) * (T * Y * RB)) * QB = X * Y := by
    calc Pmat * ((L * X * S) * (T * Y * RB)) * QB
        = (Pmat * L) * X * (S * T) * Y * (RB * QB) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 * Y * 1 := by rw [hPL, hST, hRBQB]
      _ = X * Y := by simp
  rw [hExact]
  have hidx_eq : idx = matIdx ij.1 ij.2 := ((matIdxEquiv k).apply_symm_apply idx).symm
  have hz_pack : z = packMatPair k (X, Y) := ((packMatPair k).apply_symm_apply z).symm
  rw [hidx_eq, hx_eq, hz_pack, boolToZ2_f2MM_packMatPair]

/-- **Composed Block-Submatrix + Bounded-Rank Degree-4 Compression Theorem:**
Directly combines Regime 2 (`track12_matrix_block_pullback_mm`), Regime 1
(`track12_bounded_rank_deg4_tensor_rank_le`), and Frontier A's Polarized Step B! -/
theorem track12_block_plus_rank_bounded_deg4_tensor_rank_le {n k r : ℕ} (hr : 1 ≤ r)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (RA WA WB CB : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hRA : k + Module.finrank (ZMod 2) RA ≤ n)
    (hW : k + Module.finrank (ZMod 2) WA + Module.finrank (ZMod 2) WB ≤ n)
    (hCB : k + Module.finrank (ZMod 2) CB ≤ n)
    (hBlock : ∀ (Φ : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2)),
      (∀ z, (packMatPair n).symm (Φ z) ∈ blockMatSubspace RA WA WB CB) →
      IsRankBoundedAbove3 r (C.program.pullback Φ)) :
    ∃ (Φ : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2)),
      (∀ z, (packMatPair n).symm (Φ z) ∈ blockMatSubspace RA WA WB CB) ∧
      f2MMTensorRank (k - ceilSqrt (4 * degQuotDim (C.program.pullback Φ) 2 +
        2 * (r - 1) * degQuotDim (C.program.pullback Φ) 3)) ≤ 2 * C.mcSize := by
  obtain ⟨Φ, outProj, hmem, hcomp'⟩ :=
    track12_matrix_block_pullback_mm C hcomp RA WA WB CB hRA hW hCB
  let C' : MCCircuit (k * k + k * k) (k * k) :=
    MCCircuit.mk C.mcSize (C.program.pullback Φ) outProj
  exact ⟨Φ, hmem, track12_bounded_rank_deg4_tensor_rank_le hr C' hcomp' (hBlock Φ hmem)⟩

/-- **Explicit `Θ(n)` Separation Witness (Row-Localized High-Rank Quartic vs Block Zeroing):**
For `n = 2 * m` (`m ≥ 1`) and `1 ≤ s ≤ 2 * m`, define the row-localized separated quartic
`q_loc(A) * q_loc(B)` where `q_loc(M) = ∑_{i < s} ∑_{j < m} M_{i, 2j} M_{i, 2j+1}` lives ONLY
in the first `s` rows of `M`, yet has symplectic half-rank `s * m`!
1. **Generic-cut resistance:** Under the coordinate embedding `ι : 𝔽₂^{4(sm)} →ₗ Mat n × Mat n`,
   `q_loc(A) * q_loc(B)` restricts to `deg4WallFn (s * m)` and therefore resists **EVERY**
   generic affine subspace of codimension `< s * m` (`¬ IsDegLe 3`, exact degree `4`)!
   (At `s = 1`, this requires `≥ n / 2` generic cuts!)
2. **Matrix-aware block killing:** Zeroing ONLY the first `s` rows of `A` (`dim RA = s`,
   `WA = WB = CB = ⊥`) annihilates `q_loc(A) * q_loc(B)` **IDENTICALLY TO `0`** while
   preserving exact `MM_{n - s}` (costing only `s` out of `n` dimensions)! -/
def rowLocQuad (m s : ℕ) (hs : s ≤ 2 * m) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)) : ZMod 2 :=
  ∑ i : Fin s, ∑ j : Fin m, M ⟨i.1, lt_of_lt_of_le i.isLt hs⟩ ⟨2 * j.1, by omega⟩ *
    M ⟨i.1, lt_of_lt_of_le i.isLt hs⟩ ⟨2 * j.1 + 1, by omega⟩

theorem row_localized_quartic_separation {m s : ℕ} (hm : 1 ≤ m) (hs1 : 1 ≤ s) (hs : s ≤ 2 * m) :
    let w : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) × Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) → ZMod 2 :=
      fun p => rowLocQuad m s hs p.1 * rowLocQuad m s hs p.2
    -- (1) Generic-cut resistance: contains deg4WallFn (s * m), resisting every < s * m affine cut!
    (∃ ι : (Fin (4 * (s * m)) → ZMod 2) →ₗ[ZMod 2]
        (Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) × Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)),
      (∀ z, w (ι z) = deg4WallFn (s * m) z) ∧
      (∀ (K : Submodule (ZMod 2) (Fin (4 * (s * m)) → ZMod 2)),
        4 * (s * m) - Module.finrank (ZMod 2) K < s * m →
        ∀ shift : Fin (4 * (s * m)) → ZMod 2,
          ¬ IsDegLe 3 (fun x : K => w (ι (x.1 + shift))))) ∧
    -- (2) Matrix-aware block killing: dim RA = s kills w identically while keeping exact MM_{2m - s}!
    (∃ RA : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      Module.finrank (ZMod 2) RA = s ∧
      (∀ p ∈ blockMatSubspace RA ⊥ ⊥ ⊥, w p = 0) ∧
      (2 * m - s) + Module.finrank (ZMod 2) RA ≤ 2 * m) := by
  intro w
  constructor
  · -- Build coordinate embedding ι placing z_{0..2sm-1} in rows 0..s-1 of A and z_{2sm..4sm-1} in rows 0..s-1 of B
    let ι : (Fin (4 * (s * m)) → ZMod 2) →ₗ[ZMod 2]
        (Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) × Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)) :=
      { toFun := fun z =>
          (Matrix.of fun r c =>
            if h : r.1 < s then z ⟨2 * (r.1 * m + c.1 / 2) + c.1 % 2, by
              have hc : c.1 / 2 < m := by omega
              have hr : r.1 * m + c.1 / 2 < s * m := by
                calc r.1 * m + c.1 / 2 < r.1 * m + m := Nat.add_lt_add_left hc _
                  _ = (r.1 + 1) * m := by ring
                  _ ≤ s * m := Nat.mul_le_mul_right m h
              omega⟩ else 0,
           Matrix.of fun r c =>
            if h : r.1 < s then z ⟨2 * (s * m) + 2 * (r.1 * m + c.1 / 2) + c.1 % 2, by
              have hc : c.1 / 2 < m := by omega
              have hr : r.1 * m + c.1 / 2 < s * m := by
                calc r.1 * m + c.1 / 2 < r.1 * m + m := Nat.add_lt_add_left hc _
                  _ = (r.1 + 1) * m := by ring
                  _ ≤ s * m := Nat.mul_le_mul_right m h
              omega⟩ else 0)
        map_add' := fun z₁ z₂ => by
          apply Prod.ext <;> (ext r c; by_cases h : r.1 < s <;> simp [h])
        map_smul' := fun c z => by
          apply Prod.ext <;> (ext r c'; by_cases h : r.1 < s <;> simp [h]) }
    have hEq : ∀ z, w (ι z) = deg4WallFn (s * m) z := by
      intro z
      let e : Fin s × Fin m ≃ Fin (s * m) :=
        { toFun := fun p => ⟨p.1.1 * m + p.2.1, by
            calc p.1.1 * m + p.2.1 < p.1.1 * m + m := Nat.add_lt_add_left p.2.isLt _
              _ = (p.1.1 + 1) * m := by ring
              _ ≤ s * m := Nat.mul_le_mul_right m p.1.isLt⟩
          invFun := fun k => (⟨k.1 / m, Nat.div_lt_of_lt_mul (mul_comm s m ▸ k.isLt)⟩,
                              ⟨k.1 % m, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨i, j⟩ => by
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [mul_comm i.1 m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt j.isLt, add_zero]
            · apply Fin.ext; dsimp only
              rw [mul_comm i.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          right_inv := fun k => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
      have hL : rowLocQuad m s hs (ι z).1 = quadHalfLeft (s * m) z := by
        unfold rowLocQuad quadHalfLeft
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hi : (e.symm k).1.1 < s := (e.symm k).1.isLt
        have hk : (e.symm k).1.1 * m + (e.symm k).2.1 = k.1 := by
          have := congrArg Fin.val (e.apply_symm_apply k); simpa [e] using this
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hi, ↓reduceDIte]
        congr 1
        · exact congrArg z (Fin.ext (by dsimp only; omega))
        · exact congrArg z (Fin.ext (by dsimp only; omega))
      have hR : rowLocQuad m s hs (ι z).2 = quadHalfRight (s * m) z := by
        unfold rowLocQuad quadHalfRight
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hi : (e.symm k).1.1 < s := (e.symm k).1.isLt
        have hk : (e.symm k).1.1 * m + (e.symm k).2.1 = k.1 := by
          have := congrArg Fin.val (e.apply_symm_apply k); simpa [e] using this
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hi, ↓reduceDIte]
        congr 1
        · exact congrArg z (Fin.ext (by dsimp only; omega))
        · exact congrArg z (Fin.ext (by dsimp only; omega))
      change rowLocQuad m s hs (ι z).1 * rowLocQuad m s hs (ι z).2 = _
      rw [hL, hR]; rfl
    refine ⟨ι, hEq, fun K hcodim shift => ?_⟩
    have hfn : (fun x : K => w (ι (x.1 + shift))) = fun x : K => deg4WallFn (s * m) (x.1 + shift) :=
      funext fun x => hEq _
    rw [hfn]
    exact deg4_wall_affine_subspace_resists_lt_r_cuts (Nat.one_le_iff_ne_zero.mpr (by positivity))
      K hcodim shift
  · -- Take RA = span { e_0, ..., e_{s-1} } = { u | ∀ r ≥ s, u r = 0 }
    let RA : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
      { carrier := { u | ∀ r : Fin (2 * m), s ≤ r.1 → u r = 0 }
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {u v} hu hv r hr => by simp [hu r hr, hv r hr]
        smul_mem' := fun c {u} hu r hr => by simp [hu r hr] }
    have hRA_dim : Module.finrank (ZMod 2) RA = s := by
      let e : RA ≃ₗ[ZMod 2] (Fin s → ZMod 2) :=
        { toFun := fun u i => u.1 ⟨i.1, lt_of_lt_of_le i.isLt hs⟩
          invFun := fun v => ⟨fun r => if h : r.1 < s then v ⟨r.1, h⟩ else 0,
            fun r hr => by simp [Nat.not_lt.mpr hr]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun u => Subtype.ext (funext fun r => by
            by_cases hr : r.1 < s
            · simp [hr]
            · simp [hr, u.2 r (Nat.le_of_not_lt hr)])
          right_inv := fun v => funext fun i => by simp [i.isLt] }
      rw [e.finrank_eq, Module.finrank_fin_fun]
    refine ⟨RA, hRA_dim, fun p hp => ?_, by omega⟩
    have hA0 : rowLocQuad m s hs p.1 = 0 := by
      unfold rowLocQuad
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      let ei : Fin (2 * m) → ZMod 2 := Pi.single (M := fun _ => ZMod 2) (⟨i.1, lt_of_lt_of_le i.isLt hs⟩ : Fin (2 * m)) (1 : ZMod 2)
      have hei : ei ∈ RA := fun r hr => by
        change Pi.single (M := fun _ => ZMod 2) (⟨i.1, lt_of_lt_of_le i.isLt hs⟩ : Fin (2 * m)) (1 : ZMod 2) r = 0
        exact Pi.single_eq_of_ne (fun heq => by
          have hi : i.1 < s := i.isLt
          have hval : r.1 = i.1 := congrArg Fin.val heq
          omega) _
      have hzero := congrFun (hp.1 ei hei) ⟨2 * j.1, by omega⟩
      rw [Pi.zero_apply] at hzero
      have hval : p.1ᵀ.mulVec ei ⟨2 * j.1, by omega⟩ =
          p.1 ⟨i.1, lt_of_lt_of_le i.isLt hs⟩ ⟨2 * j.1, by omega⟩ := by
        change dotProduct (fun r => p.1 r ⟨2 * j.1, by omega⟩) ei = _
        simp [dotProduct, ei, Pi.single_apply]
      rw [hval] at hzero
      rw [hzero, zero_mul]
    change rowLocQuad m s hs p.1 * rowLocQuad m s hs p.2 = 0
    rw [hA0, zero_mul]

/-!
================================================================================
SECTION 5: [FRONTIER B WALLS] — Matching Sharp Thresholds & Delocalized Walls
================================================================================

Three matching walls pinning down the exact limits of Frontier B:

1. **Wall 1 (`c_{4→2}(r) = r + 1` Exact Tightness):**
   For every `r ≥ 1`, the explicit degree-4 wire
   `deg4WallDeg2Fn r z = (A_r(z_{<4r}) + z_{4r}) * (B_r(z_{<4r}) + z_{4r+1})`
   on `𝔽₂^{4r+2}` has both factors of symplectic half-rank `r`, is killed identically by
   `r + 1` linear cuts, AND resists **EVERY affine subspace of codimension `≤ r`** for
   dropping to `IsDegLe 2` (`deg4_wall_to_deg2_resists_le_r_cuts`).
   In particular, our Section 4 peeling cost `r + 1` per rank-`r` quartic (and `2` at `r = 1`)
   is **100% SHARP**!

2. **Wall 2 (Separated Full-Rank `(A, B)` Quartic Dichotomy):**
   For `n = 2m`, `sepFullQuartic m (A, B) = fullMatQuad m A * fullMatQuad m B` resists EVERY
   injective linear `MM_k` embedding `(ΦA, ΦB)` with `2 k² > n²` (`¬ IsDegLe 3`), YET at
   `k = m = n / 2` an explicit even-column submatrix embedding kills it identically while
   preserving exact `MM_m` (`separated_full_rank_quartic_dichotomy`).

3. **Wall 3 (Delocalized Separated `(A, B)` Quartic Wall Against ALL Submatrix Embeddings):**
   For every `n, k` with `2 * k * n < k² * (k² - 1) / 2` (asymptotically `k ≳ (4 n)^{1/3}`),
   there EXISTS a separated `(A, B)` quartic `q*(A) * q*(B)` (`IsDegLe 2 q*`) that retains
   exact algebraic degree `4` (`¬ IsDegLe 3`) on **EVERY** full-rank `k × k` submatrix
   embedding `A = L X S, B = T Y R` (`exists_delocalized_separated_quartic_resisting_submatrix_mm`).
-/

/-! ### Wall 1: Exact Sharpness `c_{4→2}(r) = r + 1` for Dropping Rank-`r` Quartics to Degree `≤ 2` -/

/-- Projection onto the first `4r` coordinates of `𝔽₂^{4r+2}`. -/
def first4r (r : ℕ) : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (4 * r) → ZMod 2) where
  toFun z i := z ⟨i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left factor `A_r(z_{<4r}) + z_{4r}` of symplectic half-rank `r` on `𝔽₂^{4r+2}`. -/
def deg4WallDeg2Left (r : ℕ) (z : Fin (4 * r + 2) → ZMod 2) : ZMod 2 :=
  quadHalfLeft r (first4r r z) + z ⟨4 * r, by omega⟩

/-- Right factor `B_r(z_{<4r}) + z_{4r+1}` of symplectic half-rank `r` on `𝔽₂^{4r+2}`. -/
def deg4WallDeg2Right (r : ℕ) (z : Fin (4 * r + 2) → ZMod 2) : ZMod 2 :=
  quadHalfRight r (first4r r z) + z ⟨4 * r + 1, by omega⟩

/-- The sharp degree-4 wall witness for dropping to `IsDegLe 2`:
`ŵ_r(z) = (A_r(z_{<4r}) + z_{4r}) * (B_r(z_{<4r}) + z_{4r+1})` on `𝔽₂^{4r+2}`. -/
def deg4WallDeg2Fn (r : ℕ) (z : Fin (4 * r + 2) → ZMod 2) : ZMod 2 :=
  deg4WallDeg2Left r z * deg4WallDeg2Right r z

/-- Matching upper bound: both factors of `deg4WallDeg2Fn r` have symplectic half-rank `≤ r`,
and `r + 1` linear cuts kill `deg4WallDeg2Fn r` identically to `0`. -/
theorem deg4WallDeg2Fn_rank_and_upper_bound (r : ℕ) :
    HasSympHalfRankLe r (deg4WallDeg2Left r) ∧
    HasSympHalfRankLe r (deg4WallDeg2Right r) ∧
    ∃ K : Submodule (ZMod 2) (Fin (4 * r + 2) → ZMod 2),
      (4 * r + 2) - Module.finrank (ZMod 2) K = r + 1 ∧
      ∀ x ∈ K, deg4WallDeg2Fn r x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => coordLin ⟨2 * i.1, by omega⟩,
            fun i => coordLin ⟨2 * i.1 + 1, by omega⟩,
            coordLin ⟨4 * r, by omega⟩, 0, fun z => ?_⟩
    simp [deg4WallDeg2Left, quadHalfLeft, first4r, coordLin]
  · refine ⟨fun i => coordLin ⟨2 * r + 2 * i.1, by omega⟩,
            fun i => coordLin ⟨2 * r + 2 * i.1 + 1, by omega⟩,
            coordLin ⟨4 * r + 1, by omega⟩, 0, fun z => ?_⟩
    simp [deg4WallDeg2Right, quadHalfRight, first4r, coordLin]
  · let π : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (r + 1) → ZMod 2) :=
      { toFun := fun z i => if h : i.1 < r then z ⟨2 * i.1, by omega⟩ else z ⟨4 * r, by omega⟩
        map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
    have hsurj : Function.Surjective π := by
      intro v
      refine ⟨fun j =>
        if h1 : j.1 < 2 * r ∧ j.1 % 2 = 0 then v ⟨j.1 / 2, by omega⟩
        else if j.1 = 4 * r then v ⟨r, Nat.lt_succ_self r⟩
        else 0, ?_⟩
      funext i
      by_cases hi : i.1 < r
      · simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]
        have hcond : 2 * i.1 < 2 * r ∧ (2 * i.1) % 2 = 0 := ⟨by omega, Nat.mul_mod_right 2 i.1⟩
        simp only [hcond]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]
        have hnot1 : ¬ (4 * r < 2 * r ∧ (4 * r) % 2 = 0) := by omega
        simp only [hnot1, ↓reduceDIte, ↓reduceIte]
        exact congrArg v (Fin.ext (by dsimp only; omega))
    refine ⟨LinearMap.ker π, ?_, ?_⟩
    · have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      omega
    · intro x hx
      have hL0 : deg4WallDeg2Left r x = 0 := by
        unfold deg4WallDeg2Left quadHalfLeft first4r
        have hlast : x ⟨4 * r, by omega⟩ = 0 := by
          have h := congrFun (LinearMap.mem_ker.mp hx) ⟨r, Nat.lt_succ_self r⟩
          simpa [π] using h
        have hsum : ∑ i : Fin r, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi : x ⟨2 * i.1, by omega⟩ = 0 := by
            have h := congrFun (LinearMap.mem_ker.mp hx) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
            simpa [π, i.isLt] using h
          rw [hi, zero_mul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsum, hlast, add_zero]
      unfold deg4WallDeg2Fn
      rw [hL0, zero_mul]

/-- Shift-invariance of `polarForm` for any quadratic (`IsDegLe 2`) function. -/
lemma polarForm_translate_eq {E : Type*} [AddCommGroup E] {q : E → ZMod 2}
    (hq : IsDegLe 2 q) (a u v : E) :
    polarForm (fun x => q (x + a)) u v = polarForm q u v := by
  have h0 := congrFun (hq ![a, u, v]) 0
  have hdiff : f2Deriv a (f2Deriv u (f2Deriv v q)) 0 =
      polarForm (fun x => q (x + a)) u v + polarForm q u v := by
    simp only [f2Deriv, polarForm, zero_add]
    have h1 : q (a + u + v) = q (u + v + a) := by congr 1; abel
    have h2 : q (a + u) = q (u + a) := by rw [add_comm]
    have h3 : q (a + v) = q (v + a) := by rw [add_comm]
    rw [h1, h2, h3]; ring
  have hsum : polarForm (fun x => q (x + a)) u v + polarForm q u v = 0 := by
    rw [← hdiff]; exact h0
  calc polarForm (fun x => q (x + a)) u v
      = (polarForm (fun x => q (x + a)) u v + polarForm q u v) + polarForm q u v := by
          rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm q u v := by rw [hsum, zero_add]

/-- **[FRONTIER B WALL 1 — Exact Sharp Lower Bound `c_{4→2}(r) = r + 1`]:**
For EVERY `r ≥ 1`, EVERY subspace `K ≤ 𝔽₂^{4r+2}` of codimension `≤ r`, and EVERY affine shift `s`,
the rank-`r` quartic `deg4WallDeg2Fn r` restricted to `K + s` STILL has degree `≥ 3` (`¬ IsDegLe 2`)!
Thus `r + 1` linear cuts per rank-`r` quartic (and `2` cuts at `r = 1`) is **100% SHARP**! -/
theorem deg4_wall_to_deg2_resists_le_r_cuts {r : ℕ} (hr1 : 1 ≤ r)
    (K : Submodule (ZMod 2) (Fin (4 * r + 2) → ZMod 2))
    (hcodim : (4 * r + 2) - Module.finrank (ZMod 2) K ≤ r)
    (s : Fin (4 * r + 2) → ZMod 2) :
    ¬ IsDegLe 2 (fun x : K => deg4WallDeg2Fn r (x.1 + s)) := by
  let πK : K →ₗ[ZMod 2] (Fin (4 * r) → ZMod 2) := (first4r r).comp K.subtype
  let Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2) := LinearMap.range πK
  have hrn := LinearMap.finrank_range_add_finrank_ker πK
  have hker_first4r : Module.finrank (ZMod 2) (LinearMap.ker (first4r r)) = 2 := by
    let e : LinearMap.ker (first4r r) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      { toFun := fun x i => if i = 0 then x.1 ⟨4 * r, by omega⟩ else x.1 ⟨4 * r + 1, by omega⟩
        invFun := fun v =>
          ⟨fun j => if j.1 = 4 * r then v 0 else if j.1 = 4 * r + 1 then v 1 else 0, by
            funext i; change (if i.1 = 4 * r then v 0 else if i.1 = 4 * r + 1 then v 1 else 0) = 0
            have hi : i.1 < 4 * r := i.isLt
            simp [show i.1 ≠ 4 * r by omega, show i.1 ≠ 4 * r + 1 by omega]⟩
        map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl
        left_inv := fun x => Subtype.ext (funext fun j => by
          by_cases hj0 : j.1 = 4 * r
          · have hj : j = ⟨4 * r, by omega⟩ := Fin.ext hj0
            simp [hj]
          · by_cases hj1 : j.1 = 4 * r + 1
            · have hj : j = ⟨4 * r + 1, by omega⟩ := Fin.ext hj1
              simp [hj]
            · have hlt : j.1 < 4 * r := by omega
              have h0 := congrFun (LinearMap.mem_ker.mp x.2) ⟨j.1, hlt⟩
              have hj : (⟨j.1, by omega⟩ : Fin (4 * r + 2)) = j := Fin.ext rfl
              simp only [hj0, ↓reduceIte, hj1]
              simpa [first4r, hj] using h0.symm)
        right_inv := fun v => funext fun i => by fin_cases i <;> simp }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hker_le : (LinearMap.ker πK).map K.subtype ≤ LinearMap.ker (first4r r) := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  have hker_dim_eq : Module.finrank (ZMod 2) ((LinearMap.ker πK).map K.subtype) =
      Module.finrank (ZMod 2) (LinearMap.ker πK) := Submodule.finrank_map_subtype_eq K _
  have hker_le2 : Module.finrank (ZMod 2) (LinearMap.ker πK) ≤ 2 := by
    have := Submodule.finrank_mono hker_le; omega
  intro hdeg2
  by_cases hlt2 : Module.finrank (ZMod 2) (LinearMap.ker πK) < 2
  · -- Case 1: Fewer than r cuts hit the first 4r coordinates, so deg4WallFn r survives at degree 4!
    have hZ_codim : 4 * r - Module.finrank (ZMod 2) Z < r := by
      have hK_le : Module.finrank (ZMod 2) K ≤ 4 * r + 2 := by
        have := Submodule.finrank_le K; rwa [Module.finrank_fin_fun] at this
      change 4 * r - Module.finrank (ZMod 2) (LinearMap.range πK) < r
      omega
    have hdeg3 : IsDegLe 3 (fun x : K => deg4WallDeg2Fn r (x.1 + s)) :=
      isDegLe_mono (by omega) hdeg2
    -- Subtract the degree ≤ 3 cross terms to conclude deg4WallFn r (πK x + π s) has IsDegLe 3 on K
    have hwallK_deg3 : IsDegLe 3 (fun x : K => deg4WallFn r (πK x + first4r r s)) := by
      let L0 : K → ZMod 2 := fun x => x.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩
      let L1 : K → ZMod 2 := fun x => x.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩
      let qA : K → ZMod 2 := fun x => quadHalfLeft r (πK x + first4r r s)
      let qB : K → ZMod 2 := fun x => quadHalfRight r (πK x + first4r r s)
      have hL0 : IsDegLe 1 L0 := isDegLe_add
        (isDegLe_linear 1 le_rfl ((coordLin ⟨4 * r, by omega⟩).comp K.subtype)) (isDegLe_const 1 _)
      have hL1 : IsDegLe 1 L1 := isDegLe_add
        (isDegLe_linear 1 le_rfl ((coordLin ⟨4 * r + 1, by omega⟩).comp K.subtype)) (isDegLe_const 1 _)
      have hqA : IsDegLe 2 qA :=
        isDegLe_comp_linear (f := fun z => quadHalfLeft r (z + first4r r s)) πK
          (isDegLe_translate (first4r r s) (quadHalfLeft_isDegLe_two r))
      have hqB : IsDegLe 2 qB :=
        isDegLe_comp_linear (f := fun z => quadHalfRight r (z + first4r r s)) πK
          (isDegLe_translate (first4r r s) (quadHalfRight_isDegLe_two r))
      have hId : (fun x : K => deg4WallFn r (πK x + first4r r s)) =
          (fun x : K => deg4WallDeg2Fn r (x.1 + s)) +
          (fun x : K => L0 x * qB x) +
          (fun x : K => L1 x * qA x) +
          (fun x : K => L0 x * L1 x) := by
        funext x
        have hπ : first4r r (x.1 + s) = πK x + first4r r s := map_add (first4r r) x.1 s
        simp only [Pi.add_apply, deg4WallDeg2Fn, deg4WallDeg2Left, deg4WallDeg2Right,
          deg4WallFn, hπ, L0, L1, qA, qB]
        have h4 : ∀ a b c d : ZMod 2, a * b = (a + c) * (b + d) + c * b + d * a + c * d := by decide
        exact h4 _ _ _ _
      rw [hId]
      refine isDegLe_add (isDegLe_add (isDegLe_add hdeg3 ?_) ?_) ?_
      · exact isDegLe_mul hL0 hqB
      · exact isDegLe_mul hL1 hqA
      · exact isDegLe_mono (by omega) (isDegLe_mul hL0 hL1)
    -- Lift Z back to K via a linear right-inverse sec : Z →ₗ K of πK
    obtain ⟨bZ⟩ : Nonempty (Module.Basis (Fin (Module.finrank (ZMod 2) Z)) (ZMod 2) Z) :=
      ⟨Module.finBasis (ZMod 2) Z⟩
    have hex_pre : ∀ i : Fin (Module.finrank (ZMod 2) Z), ∃ x : K, πK x = (bZ i).1 :=
      fun i => LinearMap.mem_range.mp (bZ i).2
    choose pre hpre using hex_pre
    let sec : Z →ₗ[ZMod 2] K :=
      { toFun := fun y => ∑ i, bZ.equivFun y i • pre i
        map_add' := fun y₁ y₂ => by
          simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hsec : ∀ y : Z, πK (sec y) = y.1 := by
      intro y
      have hy : y = ∑ i, bZ.equivFun y i • bZ i := (bZ.sum_equivFun y).symm
      have hy' : y.1 = ∑ i, bZ.equivFun y i • (bZ i).1 := by
        have h := congrArg Z.subtype hy
        rw [map_sum] at h
        exact h.trans (Finset.sum_congr rfl fun i _ => map_smul Z.subtype _ _)
      calc πK (sec y)
          = ∑ i, bZ.equivFun y i • πK (pre i) := by simp [sec, map_sum, map_smul]
        _ = ∑ i, bZ.equivFun y i • (bZ i).1 := by simp_rw [hpre]
        _ = y.1 := hy'.symm
    have hwallZ_deg3 : IsDegLe 3 (fun y : Z => deg4WallFn r (y.1 + first4r r s)) := by
      have heq : (fun y : Z => deg4WallFn r (y.1 + first4r r s)) =
          fun y : Z => (fun x : K => deg4WallFn r (πK x + first4r r s)) (sec y) := by
        funext y; dsimp only; rw [hsec y]
      rw [heq]
      exact isDegLe_comp_linear (f := fun x : K => deg4WallFn r (πK x + first4r r s)) sec hwallK_deg3
    exact deg4_wall_affine_subspace_resists_lt_r_cuts hr1 Z hZ_codim (first4r r s) hwallZ_deg3
  · -- Case 2: finrank (ker πK) = 2, so e_{4r}, e_{4r+1} ∈ K; differentiating along them forces
    -- Z = range πK (dim ≥ 3r) to be simultaneously isotropic for A_r and B_r (max dim = 2r)!
    have hker_eq2 : Module.finrank (ZMod 2) (LinearMap.ker πK) = 2 := by omega
    have hker_eq_all : (LinearMap.ker πK).map K.subtype = LinearMap.ker (first4r r) :=
      Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    let e0 : Fin (4 * r + 2) → ZMod 2 := Pi.single (M := fun _ => ZMod 2) ⟨4 * r, by omega⟩ (1 : ZMod 2)
    let e1 : Fin (4 * r + 2) → ZMod 2 := Pi.single (M := fun _ => ZMod 2) ⟨4 * r + 1, by omega⟩ (1 : ZMod 2)
    have he0_ker : e0 ∈ LinearMap.ker (first4r r) := by
      funext i; change Pi.single (M := fun _ => ZMod 2) (⟨4 * r, by omega⟩ : Fin (4 * r + 2)) (1 : ZMod 2) ⟨i.1, by omega⟩ = 0
      exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
    have he1_ker : e1 ∈ LinearMap.ker (first4r r) := by
      funext i; change Pi.single (M := fun _ => ZMod 2) (⟨4 * r + 1, by omega⟩ : Fin (4 * r + 2)) (1 : ZMod 2) ⟨i.1, by omega⟩ = 0
      exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
    have he0K : e0 ∈ K := by
      rw [← hker_eq_all] at he0_ker; exact Submodule.map_subtype_le K _ he0_ker
    have he1K : e1 ∈ K := by
      rw [← hker_eq_all] at he1_ker; exact Submodule.map_subtype_le K _ he1_ker
    have hd0 : IsDegLe 1 (f2Deriv ⟨e0, he0K⟩ (fun x : K => deg4WallDeg2Fn r (x.1 + s))) :=
      (isDegLe_succ_iff.mp hdeg2) ⟨e0, he0K⟩
    have hd1 : IsDegLe 1 (f2Deriv ⟨e1, he1K⟩ (fun x : K => deg4WallDeg2Fn r (x.1 + s))) :=
      (isDegLe_succ_iff.mp hdeg2) ⟨e1, he1K⟩
    -- Compute f2Deriv e0 = quadHalfRight (πK x + π s) + (x + s)_{4r+1}
    have hf0 : f2Deriv ⟨e0, he0K⟩ (fun x : K => deg4WallDeg2Fn r (x.1 + s)) =
        fun x : K => quadHalfRight r (πK x + first4r r s) + (x.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩) := by
      funext x
      simp only [f2Deriv, deg4WallDeg2Fn, deg4WallDeg2Left, deg4WallDeg2Right]
      have hπ : first4r r (x.1 + e0 + s) = πK x + first4r r s := by
        rw [map_add, map_add, LinearMap.mem_ker.mp he0_ker, add_zero]; rfl
      have hπ' : first4r r (x.1 + s) = πK x + first4r r s := map_add (first4r r) x.1 s
      have hc0 : (x.1 + e0 + s) ⟨4 * r, by omega⟩ = x.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩ + 1 := by
        simp only [Pi.add_apply, e0, Pi.single_eq_same]; ring
      have hc1 : (x.1 + e0 + s) ⟨4 * r + 1, by omega⟩ = x.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩ := by
        have hne : (⟨4 * r + 1, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨4 * r, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp only [Pi.add_apply, e0, Pi.single_eq_of_ne hne, add_zero]
      change (quadHalfLeft r (first4r r (x.1 + e0 + s)) + (x.1 + e0 + s) ⟨4 * r, by omega⟩) *
          (quadHalfRight r (first4r r (x.1 + e0 + s)) + (x.1 + e0 + s) ⟨4 * r + 1, by omega⟩) +
        (quadHalfLeft r (first4r r (x.1 + s)) + (x.1 + s) ⟨4 * r, by omega⟩) *
          (quadHalfRight r (first4r r (x.1 + s)) + (x.1 + s) ⟨4 * r + 1, by omega⟩) = _
      rw [hπ, hπ', hc0, hc1]
      simp only [Pi.add_apply]
      have h2 : ∀ a b : ZMod 2, (a + 1) * b + a * b = b := by decide
      simpa [add_assoc] using h2 (quadHalfLeft r (πK x + first4r r s) + x.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩)
        (quadHalfRight r (πK x + first4r r s) + (x.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩))
    -- Compute f2Deriv e1 = quadHalfLeft (πK x + π s) + (x + s)_{4r}
    have hf1 : f2Deriv ⟨e1, he1K⟩ (fun x : K => deg4WallDeg2Fn r (x.1 + s)) =
        fun x : K => quadHalfLeft r (πK x + first4r r s) + (x.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩) := by
      funext x
      simp only [f2Deriv, deg4WallDeg2Fn, deg4WallDeg2Left, deg4WallDeg2Right]
      have hπ : first4r r (x.1 + e1 + s) = πK x + first4r r s := by
        rw [map_add, map_add, LinearMap.mem_ker.mp he1_ker, add_zero]; rfl
      have hπ' : first4r r (x.1 + s) = πK x + first4r r s := map_add (first4r r) x.1 s
      have hc0 : (x.1 + e1 + s) ⟨4 * r, by omega⟩ = x.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩ := by
        have hne : (⟨4 * r, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨4 * r + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp only [Pi.add_apply, e1, Pi.single_eq_of_ne hne, add_zero]
      have hc1 : (x.1 + e1 + s) ⟨4 * r + 1, by omega⟩ = x.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩ + 1 := by
        simp only [Pi.add_apply, e1, Pi.single_eq_same]; ring
      change (quadHalfLeft r (first4r r (x.1 + e1 + s)) + (x.1 + e1 + s) ⟨4 * r, by omega⟩) *
          (quadHalfRight r (first4r r (x.1 + e1 + s)) + (x.1 + e1 + s) ⟨4 * r + 1, by omega⟩) +
        (quadHalfLeft r (first4r r (x.1 + s)) + (x.1 + s) ⟨4 * r, by omega⟩) *
          (quadHalfRight r (first4r r (x.1 + s)) + (x.1 + s) ⟨4 * r + 1, by omega⟩) = _
      rw [hπ, hπ', hc0, hc1]
      simp only [Pi.add_apply]
      have h2 : ∀ a b : ZMod 2, a * (b + 1) + a * b = a := by decide
      simpa [add_assoc] using h2 (quadHalfLeft r (πK x + first4r r s) + (x.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩))
        (quadHalfRight r (πK x + first4r r s) + x.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩)
    rw [hf0] at hd0
    rw [hf1] at hd1
    have hpf0 : ∀ x y : K, polarForm (quadHalfRight r) (πK x) (πK y) = 0 := by
      intro x y
      obtain ⟨L, c, hLc⟩ := isDegLe_one_iff_polarForm_zero hd0
      have h0 : polarForm (fun z : K => quadHalfRight r (πK z + first4r r s) +
          (z.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩)) x y = 0 := by
        have hpf := (polarForm_eq_zero_iff_affine _).mpr ⟨L, c, hLc⟩
        exact congrFun (congrFun hpf x) y
      have haff : polarForm (fun z : K => z.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩) x y = 0 := by
        have h1 : (fun z : K => z.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩) =
            (fun z : K => ((coordLin ⟨4 * r + 1, by omega⟩).comp K.subtype) z) + (fun _ => s ⟨4 * r + 1, by omega⟩) := rfl
        rw [h1, polarForm_add_fn, polarForm_linear, polarForm_const, add_zero]
      have hsplit : (fun z : K => quadHalfRight r (πK z + first4r r s) +
            (z.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩)) =
          (fun z : K => quadHalfRight r (πK z + first4r r s)) +
          (fun z : K => z.1 ⟨4 * r + 1, by omega⟩ + s ⟨4 * r + 1, by omega⟩) := rfl
      rw [hsplit, polarForm_add_fn, haff, add_zero] at h0
      have hcomp : polarForm (fun z : K => quadHalfRight r (πK z + first4r r s)) x y =
          polarForm (fun w => quadHalfRight r (w + first4r r s)) (πK x) (πK y) := by
        simp only [polarForm, map_add, map_zero]
      rw [hcomp, polarForm_translate_eq (quadHalfRight_isDegLe_two r)] at h0
      exact h0
    have hpf1 : ∀ x y : K, polarForm (quadHalfLeft r) (πK x) (πK y) = 0 := by
      intro x y
      obtain ⟨L, c, hLc⟩ := isDegLe_one_iff_polarForm_zero hd1
      have h0 : polarForm (fun z : K => quadHalfLeft r (πK z + first4r r s) +
          (z.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩)) x y = 0 := by
        have hpf := (polarForm_eq_zero_iff_affine _).mpr ⟨L, c, hLc⟩
        exact congrFun (congrFun hpf x) y
      have haff : polarForm (fun z : K => z.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩) x y = 0 := by
        have h1 : (fun z : K => z.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩) =
            (fun z : K => ((coordLin ⟨4 * r, by omega⟩).comp K.subtype) z) + (fun _ => s ⟨4 * r, by omega⟩) := rfl
        rw [h1, polarForm_add_fn, polarForm_linear, polarForm_const, add_zero]
      have hsplit : (fun z : K => quadHalfLeft r (πK z + first4r r s) +
            (z.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩)) =
          (fun z : K => quadHalfLeft r (πK z + first4r r s)) +
          (fun z : K => z.1 ⟨4 * r, by omega⟩ + s ⟨4 * r, by omega⟩) := rfl
      rw [hsplit, polarForm_add_fn, haff, add_zero] at h0
      have hcomp : polarForm (fun z : K => quadHalfLeft r (πK z + first4r r s)) x y =
          polarForm (fun w => quadHalfLeft r (w + first4r r s)) (πK x) (πK y) := by
        simp only [polarForm, map_add, map_zero]
      rw [hcomp, polarForm_translate_eq (quadHalfLeft_isDegLe_two r)] at h0
      exact h0
    -- Z is totally isotropic for A_r + B_r = sympQuad (4r) (2r) ⟹ dim Z ≤ 2r, contradicting dim Z ≥ 3r!
    have hZ_iso : ∀ u ∈ Z, ∀ v ∈ Z, polarForm (sympQuad (4 * r) (2 * r) (by omega)) u v = 0 := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have hsum : ∀ z : Fin (4 * r) → ZMod 2,
          sympQuad (4 * r) (2 * r) (by omega) z = quadHalfLeft r z + quadHalfRight r z := by
        intro z
        unfold quadHalfLeft quadHalfRight sympQuad
        have h2r : 2 * r = r + r := by omega
        rw [← Equiv.sum_comp (finCongr h2r.symm), Fin.sum_univ_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd]
        exact congrArg₂ (· * ·)
          (congrArg z (Fin.ext (by dsimp only; omega)))
          (congrArg z (Fin.ext (by dsimp only; omega)))
      have heq_fn : sympQuad (4 * r) (2 * r) (by omega) = quadHalfLeft r + quadHalfRight r :=
        funext hsum
      rw [heq_fn, polarForm_add_fn, hpf1 x y, hpf0 x y, add_zero]
    let e4r : (Fin (4 * r) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (2 * r)) → ZMod 2) :=
      { toFun := fun u i => u ⟨i.1, by omega⟩
        invFun := fun v j => v ⟨j.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hZ_le_2r : Module.finrank (ZMod 2) Z ≤ 2 * r := by
      have hiso' : ∀ u ∈ Z.map e4r.toLinearMap, ∀ v ∈ Z.map e4r.toLinearMap,
          polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) u v = 0 := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        exact hZ_iso u hu v hv
      have hle := isotropic_finrank_le_half (m := 2 * r) (Z.map e4r.toLinearMap) hiso'
      rwa [LinearEquiv.finrank_map_eq] at hle
    have hK_le : Module.finrank (ZMod 2) K ≤ 4 * r + 2 := by
      have := Submodule.finrank_le K; rwa [Module.finrank_fin_fun] at this
    change Module.finrank (ZMod 2) (LinearMap.range πK) ≤ 2 * r at hZ_le_2r
    omega

/-! ### Shared Product-Degree-4 Lemma & Wall 2 (Separated Full-Rank `(A, B)` Quartic Dichotomy) -/

/-- **Separated Product Exact-Degree-4 Lemma:**
If `f : E₁ → 𝔽₂` and `g : E₂ → 𝔽₂` both have nonvanishing polar forms, then their separated
product `(x, y) ↦ f x * g y` has algebraic degree `≥ 4` (`¬ IsDegLe 3`). -/
lemma sep_prod_not_isDegLe_three {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    {f : E₁ → ZMod 2} {g : E₂ → ZMod 2}
    (hf : ∃ x₁ x₂ : E₁, polarForm f x₁ x₂ ≠ 0)
    (hg : ∃ y₁ y₂ : E₂, polarForm g y₁ y₂ ≠ 0) :
    ¬ IsDegLe 3 (fun p : E₁ × E₂ => f p.1 * g p.2) := by
  rcases hf with ⟨x₁, x₂, hfx⟩
  rcases hg with ⟨y₁, y₂, hgy⟩
  intro h3
  have h0 := congrFun (h3 ![(x₁, (0 : E₂)), (x₂, 0), ((0 : E₁), y₁), (0, y₂)]) (0, 0)
  have hstep1 : f2Deriv ((0 : E₁), y₂) (fun p : E₁ × E₂ => f p.1 * g p.2) =
      fun p => f p.1 * f2Deriv y₂ g p.2 := by
    funext ⟨x, y⟩; simp only [f2Deriv, Prod.mk_add_mk, add_zero, mul_add]
  have hstep2 : f2Deriv ((0 : E₁), y₁) (fun p : E₁ × E₂ => f p.1 * f2Deriv y₂ g p.2) =
      fun p => f p.1 * f2Deriv y₁ (f2Deriv y₂ g) p.2 := by
    funext ⟨x, y⟩; simp only [f2Deriv, Prod.mk_add_mk, add_zero, mul_add]
  have hstep3 : f2Deriv (x₂, (0 : E₂)) (fun p : E₁ × E₂ => f p.1 * f2Deriv y₁ (f2Deriv y₂ g) p.2) =
      fun p => f2Deriv x₂ f p.1 * f2Deriv y₁ (f2Deriv y₂ g) p.2 := by
    funext ⟨x, y⟩; simp only [f2Deriv, Prod.mk_add_mk, add_zero, add_mul]
  have hstep4 : f2Deriv (x₁, (0 : E₂)) (fun p : E₁ × E₂ => f2Deriv x₂ f p.1 * f2Deriv y₁ (f2Deriv y₂ g) p.2) =
      fun p => f2Deriv x₁ (f2Deriv x₂ f) p.1 * f2Deriv y₁ (f2Deriv y₂ g) p.2 := by
    funext ⟨x, y⟩; simp only [f2Deriv, Prod.mk_add_mk, add_zero, add_mul]
  change f2Deriv (x₁, (0 : E₂))
    (f2Deriv (x₂, (0 : E₂))
      (f2Deriv ((0 : E₁), y₁)
        (f2Deriv ((0 : E₁), y₂) (fun p : E₁ × E₂ => f p.1 * g p.2)))) (0, 0) = 0 at h0
  rw [hstep1, hstep2, hstep3, hstep4] at h0
  dsimp only at h0
  have hpf1 : f2Deriv x₁ (f2Deriv x₂ f) 0 = polarForm f x₁ x₂ := by
    rw [f2Deriv_two_eq, zero_add, zero_add]; rfl
  have hpf2 : f2Deriv y₁ (f2Deriv y₂ g) 0 = polarForm g y₁ y₂ := by
    rw [f2Deriv_two_eq, zero_add, zero_add]; rfl
  rw [hpf1, hpf2] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hfx h1
  · exact hgy h2

/-- Full-rank quadratic form `q_full(A) = ∑_{i < 2m} ∑_{j < m} A_{i, 2j} * A_{i, 2j+1}` on `Mat_{2m}`. -/
def fullMatQuad (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)) : ZMod 2 :=
  ∑ i : Fin (2 * m), ∑ j : Fin m, A i ⟨2 * j.1, by omega⟩ * A i ⟨2 * j.1 + 1, by omega⟩

/-- Separated full-rank `(A, B)` quartic `sepFullQuartic m (A, B) = fullMatQuad m A * fullMatQuad m B`. -/
def sepFullQuartic (m : ℕ)
    (p : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) × Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)) : ZMod 2 :=
  fullMatQuad m p.1 * fullMatQuad m p.2

/-- Helper: any injective linear map `Φ : Mat_k →ₗ Mat_{2m}` with `2 k² > (2m)²` cannot make
`fullMatQuad m ∘ Φ` totally isotropic. -/
private lemma fullMatQuad_noniso_of_inj {m k : ℕ} (hk : (2 * m) * (2 * m) < 2 * k * k)
    (Φ : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2]
      Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2))
    (hΦinj : Function.Injective Φ) :
    ∃ X₁ X₂ : Matrix (Fin k) (Fin k) (ZMod 2), polarForm (fun X => fullMatQuad m (Φ X)) X₁ X₂ ≠ 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : 0 < k := by
      by_contra h; push Not at h
      have hk' : k = 0 := by omega
      subst hk'; simp at hk
    -- impossible: Φ : Mat_k →ₗ Mat_0 injective forces k² = 0!
    exfalso
    have hdim := LinearMap.finrank_range_of_inj hΦinj
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rw [(matFlattenEquiv k).finrank_eq, Module.finrank_fin_fun] at hdim
    rw [(matFlattenEquiv (2 * 0)).finrank_eq, Module.finrank_fin_fun] at hle
    have : 0 < k * k := Nat.mul_pos hk0 hk0
    omega
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have h2mpos : 0 < 2 * m := by omega
    let eIdx : Fin (2 * (2 * m * m)) ≃ Fin (2 * m) × Fin (2 * m) :=
      { toFun := fun t =>
          (⟨t.1 / (2 * m), Nat.div_lt_of_lt_mul (by
              have ht := t.isLt
              have hmul : 2 * m * (2 * m) = 2 * (2 * m * m) := by ring
              omega)⟩,
           ⟨t.1 % (2 * m), Nat.mod_lt _ h2mpos⟩)
        invFun := fun p => ⟨p.1.1 * (2 * m) + p.2.1, by
          calc p.1.1 * (2 * m) + p.2.1 < p.1.1 * (2 * m) + 2 * m := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.1 + 1) * (2 * m) := by ring
            _ ≤ (2 * m) * (2 * m) := Nat.mul_le_mul_right (2 * m) p.1.isLt
            _ = 2 * (2 * m * m) := by ring⟩
        left_inv := fun t => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod])
        right_inv := fun ⟨r, c⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp only
            rw [mul_comm r.1 (2 * m), Nat.mul_add_div h2mpos, Nat.div_eq_of_lt c.isLt, add_zero]
          · apply Fin.ext; dsimp only
            rw [mul_comm r.1 (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt] }
    let eMat : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) ≃ₗ[ZMod 2]
        (Fin (2 * (2 * m * m)) → ZMod 2) :=
      { toFun := fun A t => A (eIdx t).1 (eIdx t).2
        invFun := fun v => Matrix.of fun i j => v (eIdx.symm (i, j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun A => by ext i j; simp [eIdx.apply_symm_apply]
        right_inv := fun v => by funext t; simp [eIdx.symm_apply_apply] }
    have hq_eq : ∀ A : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2),
        fullMatQuad m A = sympQuad (2 * (2 * m * m)) (2 * m * m) le_rfl (eMat A) := by
      intro A
      unfold fullMatQuad sympQuad
      let ePair : Fin (2 * m) × Fin m ≃ Fin (2 * m * m) :=
        { toFun := fun p => ⟨p.1.1 * m + p.2.1, by
            calc p.1.1 * m + p.2.1 < p.1.1 * m + m := Nat.add_lt_add_left p.2.isLt _
              _ = (p.1.1 + 1) * m := by ring
              _ ≤ (2 * m) * m := Nat.mul_le_mul_right m p.1.isLt⟩
          invFun := fun t =>
            (⟨t.1 / m, Nat.div_lt_of_lt_mul (mul_comm (2 * m) m ▸ t.isLt)⟩,
             ⟨t.1 % m, Nat.mod_lt _ hmpos⟩)
          left_inv := fun ⟨i, j⟩ => by
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [mul_comm i.1 m, Nat.mul_add_div hmpos, Nat.div_eq_of_lt j.isLt, add_zero]
            · apply Fin.ext; dsimp only
              rw [mul_comm i.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          right_inv := fun t => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ePair.symm]
      refine Finset.sum_congr rfl fun t _ => ?_
      set i := (ePair.symm t).1
      set j := (ePair.symm t).2
      have ht : i.1 * m + j.1 = t.1 := by
        have := congrArg Fin.val (ePair.apply_symm_apply t); simpa [ePair, i, j] using this
      have h0 : eIdx ⟨2 * t.1, by omega⟩ = (i, ⟨2 * j.1, by omega⟩) := by
        apply eIdx.symm.injective
        rw [eIdx.symm_apply_apply]
        apply Fin.ext
        change 2 * t.1 = i.1 * (2 * m) + 2 * j.1
        linarith [ht]
      have h1 : eIdx ⟨2 * t.1 + 1, by omega⟩ = (i, ⟨2 * j.1 + 1, by omega⟩) := by
        apply eIdx.symm.injective
        rw [eIdx.symm_apply_apply]
        apply Fin.ext
        change 2 * t.1 + 1 = i.1 * (2 * m) + (2 * j.1 + 1)
        linarith [ht]
      change A i ⟨2 * j.1, by omega⟩ * A i ⟨2 * j.1 + 1, by omega⟩ =
        A (eIdx ⟨2 * t.1, by omega⟩).1 (eIdx ⟨2 * t.1, by omega⟩).2 *
        A (eIdx ⟨2 * t.1 + 1, by omega⟩).1 (eIdx ⟨2 * t.1 + 1, by omega⟩).2
      rw [h0, h1]
    by_contra hall; push Not at hall
    let Z : Submodule (ZMod 2) (Fin (2 * (2 * m * m)) → ZMod 2) :=
      LinearMap.range (eMat.toLinearMap.comp Φ)
    have hiso : ∀ u ∈ Z, ∀ v ∈ Z, polarForm (sympQuad (2 * (2 * m * m)) (2 * m * m) le_rfl) u v = 0 := by
      rintro _ ⟨X₁, rfl⟩ _ ⟨X₂, rfl⟩
      have h := hall X₁ X₂
      have heq : polarForm (fun X => fullMatQuad m (Φ X)) X₁ X₂ =
          polarForm (sympQuad (2 * (2 * m * m)) (2 * m * m) le_rfl) (eMat (Φ X₁)) (eMat (Φ X₂)) := by
        simp only [polarForm, hq_eq, map_add, map_zero]
      change polarForm (sympQuad (2 * (2 * m * m)) (2 * m * m) le_rfl) (eMat (Φ X₁)) (eMat (Φ X₂)) = 0
      rwa [← heq]
    have hle := isotropic_finrank_le_half (m := 2 * m * m) Z hiso
    have hdim : Module.finrank (ZMod 2) Z = k * k := by
      have hinj : Function.Injective (eMat.toLinearMap.comp Φ) := eMat.injective.comp hΦinj
      rw [LinearMap.finrank_range_of_inj hinj, (matFlattenEquiv k).finrank_eq, Module.finrank_fin_fun]
    have h1 : (2 * m) * (2 * m) = 2 * (2 * m * m) := by ring
    have h2 : 2 * k * k = 2 * (k * k) := by ring
    omega

/-- **[FRONTIER B WALL 2 — Separated Full-Rank `(A, B)` Quartic Dichotomy]:**
For `n = 2m`:
1. **General-Embedding Wall (`2 k² > n²`):** Under EVERY pair of injective linear maps
   `ΦA, ΦB : Mat_k →ₗ Mat_{2m}`, `sepFullQuartic m (ΦA X, ΦB Y)` STILL has exact degree `4` (`¬ IsDegLe 3`)!
2. **Sharp Half-`n` Submatrix Killing (`k = m = n / 2`):** An explicit even-row/even-column
   submatrix embedding extracts exact `MM_m` (`P * ((L X S) * (T Y R)) * Q = X * Y`) while
   killing `sepFullQuartic m (L X S, T Y R) = 0` IDENTICALLY! -/
theorem separated_full_rank_quartic_dichotomy (m : ℕ) :
    (∀ (k : ℕ), (2 * m) * (2 * m) < 2 * k * k →
      ∀ (ΦA ΦB : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2]
          Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2)),
        Function.Injective ΦA → Function.Injective ΦB →
        ¬ IsDegLe 3 (fun p : Matrix (Fin k) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin k) (ZMod 2) =>
          sepFullQuartic m (ΦA p.1, ΦB p.2))) ∧
    (∃ (L T : Matrix (Fin (2 * m)) (Fin m) (ZMod 2))
       (S R P : Matrix (Fin m) (Fin (2 * m)) (ZMod 2))
       (Q : Matrix (Fin (2 * m)) (Fin m) (ZMod 2)),
      (∀ X Y : Matrix (Fin m) (Fin m) (ZMod 2), P * ((L * X * S) * (T * Y * R)) * Q = X * Y) ∧
      (∀ X Y : Matrix (Fin m) (Fin m) (ZMod 2), sepFullQuartic m (L * X * S, T * Y * R) = 0)) := by
  constructor
  · intro k hk ΦA ΦB hAinj hBinj
    change ¬ IsDegLe 3 (fun p : Matrix (Fin k) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin k) (ZMod 2) =>
      fullMatQuad m (ΦA p.1) * fullMatQuad m (ΦB p.2))
    exact sep_prod_not_isDegLe_three
      (f := fun X => fullMatQuad m (ΦA X)) (g := fun Y => fullMatQuad m (ΦB Y))
      (fullMatQuad_noniso_of_inj hk ΦA hAinj)
      (fullMatQuad_noniso_of_inj hk ΦB hBinj)
  · -- Explicit even-row/even-column submatrix embedding at k = m!
    let L : Matrix (Fin (2 * m)) (Fin m) (ZMod 2) :=
      Matrix.of fun r a => if r.1 = 2 * a.1 then 1 else 0
    let S : Matrix (Fin m) (Fin (2 * m)) (ZMod 2) :=
      Matrix.of fun a c => if c.1 = 2 * a.1 then 1 else 0
    have hSL : S * L = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (⟨2 * a.1, by omega⟩ : Fin (2 * m))]
      · by_cases hab : a = b
        · subst hab; simp [S, L]
        · have hne : 2 * a.1 ≠ 2 * b.1 := fun h => hab (Fin.ext (by omega))
          simp [S, L, hab, hne]
      · intro r _ hr
        have hne : r.1 ≠ 2 * a.1 := fun h => hr (Fin.ext h)
        simp [S, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨L, L, S, S, S, L, fun X Y => ?_, fun X Y => ?_⟩
    · calc S * ((L * X * S) * (L * Y * S)) * L
          = (S * L) * X * (S * L) * Y * (S * L) := by simp only [Matrix.mul_assoc]
        _ = 1 * X * 1 * Y * 1 := by rw [hSL]
        _ = X * Y := by simp
    · have hA0 : fullMatQuad m (L * X * S) = 0 := by
        unfold fullMatQuad
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hodd : (L * X * S) i ⟨2 * j.1 + 1, by omega⟩ = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hS0 : S b ⟨2 * j.1 + 1, by omega⟩ = 0 := by
            simp only [S, Matrix.of_apply]
            have hne : 2 * j.1 + 1 ≠ 2 * b.1 := by omega
            simp [hne]
          rw [hS0, mul_zero]
        rw [hodd, mul_zero]
      change fullMatQuad m (L * X * S) * fullMatQuad m (L * Y * S) = 0
      rw [hA0, zero_mul]

/-! ### Wall 3: Delocalized Separated `(A, B)` Quartic Wall Against ALL Full-Rank Submatrix Embeddings -/

/-- Index set of strictly upper-triangular coordinate pairs `(i, j)` with `i < j` in `Fin M`. -/
abbrev UpperIdx (M : ℕ) := { p : Fin M × Fin M // p.1 < p.2 }

/-- Exact cardinality `|UpperIdx M| = M * (M - 1) / 2`. -/
lemma card_upperIdx (M : ℕ) : Fintype.card (UpperIdx M) = M * (M - 1) / 2 := by
  let Slt := Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2
  let Seq := Finset.univ.filter fun p : Fin M × Fin M => p.1 = p.2
  let Sgt := Finset.univ.filter fun p : Fin M × Fin M => p.2 < p.1
  have hcard_lt : Fintype.card (UpperIdx M) = Slt.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
        invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard_gt : Sgt.card = Slt.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun p => ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.2).2⟩⟩
        invFun := fun p => ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.2).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard_eq : Seq.card = M := by
    rw [← Fintype.card_coe]
    calc Fintype.card Seq
        = Fintype.card (Fin M) := Fintype.card_congr
          { toFun := fun p => p.1.1
            invFun := fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            left_inv := fun p => Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp p.2).2)
            right_inv := fun _ => rfl }
      _ = M := Fintype.card_fin M
  have hdisj1 : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun p _ h1 h2 => ne_of_lt h1 h2
  have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hgt : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hlt | heq
    · exact lt_asymm (Finset.mem_filter.mp hlt).2 hgt
    · exact ne_of_gt hgt (Finset.mem_filter.mp heq).2
  have hunion : Slt ∪ Seq ∪ Sgt = Finset.univ := by
    ext p; simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htot : Slt.card + Seq.card + Sgt.card = M * M := by
    have h1 := Finset.card_union_of_disjoint hdisj2
    have h2 := Finset.card_union_of_disjoint hdisj1
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    omega
  rw [hcard_lt]
  have h2c : 2 * Slt.card = M * (M - 1) := by
    cases M with
    | zero => change 2 * Slt.card = 0; omega
    | succ k =>
      have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]; omega
  omega

/-- Homogeneous strictly-upper-triangular quadratic form `q_c(v) = ∑_{i < j} c_{i,j} v_i v_j`. -/
def upperQuad {M : ℕ} (c : UpperIdx M → ZMod 2) (v : Fin M → ZMod 2) : ZMod 2 :=
  ∑ p : UpperIdx M, c p * v p.1.1 * v p.1.2

lemma upperQuad_isDegLe_two {M : ℕ} (c : UpperIdx M → ZMod 2) : IsDegLe 2 (upperQuad c) := by
  refine isDegLe_sum Finset.univ _ fun p _ => ?_
  have h : (fun v : Fin M → ZMod 2 => c p * v p.1.1 * v p.1.2) =
      fun v => c p * (coordLin p.1.1 v * coordLin p.1.2 v) := by
    funext v; simp [coordLin, mul_assoc]
  rw [h]
  exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))

lemma polarForm_upperQuad_single {M : ℕ} (c : UpperIdx M → ZMod 2) (p : UpperIdx M) :
    polarForm (upperQuad c) (Pi.single p.1.1 1) (Pi.single p.1.2 1) = c p := by
  unfold upperQuad
  rw [polarForm_sum_fn]
  rw [Finset.sum_eq_single p]
  · have hterm : (fun v : Fin M → ZMod 2 => c p * v p.1.1 * v p.1.2) =
        fun v => c p * (coordLin p.1.1 v * coordLin p.1.2 v) := by
      funext v; simp [coordLin, mul_assoc]
    rw [hterm, polarForm_smul_fn, polarForm_mul_linear]
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [coordLin, hne, hne.symm]
  · intro q _ hqp
    have hterm : (fun v : Fin M → ZMod 2 => c q * v q.1.1 * v q.1.2) =
        fun v => c q * (coordLin q.1.1 v * coordLin q.1.2 v) := by
      funext v; simp [coordLin, mul_assoc]
    rw [hterm, polarForm_smul_fn, polarForm_mul_linear]
    simp only [coordLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨ha, hb⟩ => hqp (Subtype.ext (Prod.ext ha hb))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨ha, hb⟩ =>
      lt_asymm p.2 (ha ▸ hb ▸ q.2)
    by_cases hq1p1 : q.1.1 = p.1.1 <;> by_cases hq2p2 : q.1.2 = p.1.2 <;>
    by_cases hq1p2 : q.1.1 = p.1.2 <;> by_cases hq2p1 : q.1.2 = p.1.1 <;>
    simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every `IsDegLe 2` function `g : 𝔽₂^M → 𝔽₂` has the EXACT SAME `polarForm` as `upperQuad`
with coefficients `polarMatrix g`. -/
lemma upperQuad_polarForm_eq_of_isDegLe_two {M : ℕ} {g : (Fin M → ZMod 2) → ZMod 2}
    (hg : IsDegLe 2 g) :
    polarForm (upperQuad (fun p : UpperIdx M => polarMatrix g p.1.1 p.1.2)) = polarForm g := by
  obtain ⟨L, c0, hEq⟩ := isDegLe_two_eq_quad_add_affine hg
  have hsum_eq : ∀ x : Fin M → ZMod 2,
      upperQuad (fun p : UpperIdx M => polarMatrix g p.1.1 p.1.2) x =
        ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j),
          polarMatrix g i j * x i * x j := by
    intro x
    unfold upperQuad
    let Slt := Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2
    have h1 : (∑ p : UpperIdx M, polarMatrix g p.1.1 p.1.2 * x p.1.1 * x p.1.2) =
        ∑ p ∈ Slt, polarMatrix g p.1 p.2 * x p.1 * x p.2 := by
      refine Finset.sum_bij (fun p _ => p.1)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have hfun : g = upperQuad (fun p : UpperIdx M => polarMatrix g p.1.1 p.1.2) +
      (fun x => L x) + (fun _ => c0) := by
    funext x; rw [hEq x, ← hsum_eq x]; rfl
  funext x y
  conv_rhs => rw [hfun]
  rw [polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const, add_zero, add_zero]

open Classical in
/-- **Exact Fiber Counting for Quadratic Forms Isotropic on an Injective Linear Embedding:**
For ANY injective linear map `Ψ : 𝔽₂^d →ₗ 𝔽₂^M`, at most `|UpperIdx M → 𝔽₂| / 2^{d(d-1)/2}`
forms `c : UpperIdx M → 𝔽₂` have `polarForm (upperQuad c ∘ Ψ) = 0`. -/
lemma card_upperQuad_isotropic_on_inj_map {M d : ℕ}
    (Ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2))
    (hΨ : Function.Injective Ψ) :
    (Finset.univ.filter fun c : UpperIdx M → ZMod 2 =>
      ∀ x y : Fin d → ZMod 2, polarForm (fun u => upperQuad c (Ψ u)) x y = 0).card *
      2 ^ (d * (d - 1) / 2) ≤ Fintype.card (UpperIdx M → ZMod 2) := by
  -- Define linear restriction map Res_Ψ : (UpperIdx M → 𝔽₂) →ₗ (UpperIdx d → 𝔽₂)
  let Res : (UpperIdx M → ZMod 2) →ₗ[ZMod 2] (UpperIdx d → ZMod 2) :=
    { toFun := fun c p => polarForm (fun u => upperQuad c (Ψ u)) (Pi.single p.1.1 1) (Pi.single p.1.2 1)
      map_add' := fun c₁ c₂ => by
        funext p
        have h : (fun u => upperQuad (c₁ + c₂) (Ψ u)) =
            (fun u => upperQuad c₁ (Ψ u)) + (fun u => upperQuad c₂ (Ψ u)) := by
          funext u; simp only [upperQuad, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [h, polarForm_add_fn]; rfl
      map_smul' := fun s c => by
        funext p
        have h : (fun u => upperQuad (s • c) (Ψ u)) =
            fun u => s * upperQuad c (Ψ u) := by
          funext u; simp only [upperQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [h, polarForm_smul_fn]; rfl }
  -- Construct linear left-inverse Pinv : 𝔽₂^M →ₗ 𝔽₂^d of injective Ψ to prove Res is surjective!
  have hsurj : Function.Surjective Res := by
    let imΨ : Submodule (ZMod 2) (Fin M → ZMod 2) := LinearMap.range Ψ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl imΨ
    let eIm : (Fin d → ZMod 2) ≃ₗ[ZMod 2] imΨ := LinearEquiv.ofInjective Ψ hΨ
    let projIm : (Fin M → ZMod 2) →ₗ[ZMod 2] imΨ := Submodule.projectionOnto imΨ W hW
    let Pinv : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := eIm.symm.toLinearMap.comp projIm
    have hPinvΨ : ∀ u : Fin d → ZMod 2, Pinv (Ψ u) = u := by
      intro u
      have h1 : projIm (Ψ u) = eIm u := by
        change Submodule.projectionOnto imΨ W hW (eIm u).1 = eIm u
        exact Submodule.projectionOnto_apply_left hW (eIm u)
      change eIm.symm (projIm (Ψ u)) = u
      rw [h1, eIm.symm_apply_apply]
    intro t
    let g : (Fin M → ZMod 2) → ZMod 2 := fun v => upperQuad t (Pinv v)
    have hg : IsDegLe 2 g := isDegLe_comp_linear Pinv (upperQuad_isDegLe_two t)
    refine ⟨fun p => polarMatrix g p.1.1 p.1.2, ?_⟩
    funext p
    have hpf_eq := upperQuad_polarForm_eq_of_isDegLe_two hg
    change polarForm (fun u => upperQuad (fun q => polarMatrix g q.1.1 q.1.2) (Ψ u))
      (Pi.single p.1.1 1) (Pi.single p.1.2 1) = t p
    have h1 : polarForm (fun u => upperQuad (fun q => polarMatrix g q.1.1 q.1.2) (Ψ u))
        (Pi.single p.1.1 1) (Pi.single p.1.2 1) =
        polarForm (upperQuad (fun q => polarMatrix g q.1.1 q.1.2))
          (Ψ (Pi.single p.1.1 1)) (Ψ (Pi.single p.1.2 1)) := by
      simp only [polarForm, map_add, map_zero]
    rw [h1, hpf_eq]
    have h2 : polarForm g (Ψ (Pi.single p.1.1 1)) (Ψ (Pi.single p.1.2 1)) =
        polarForm (upperQuad t) (Pi.single p.1.1 1) (Pi.single p.1.2 1) := by
      simp only [polarForm, g, map_add, map_zero, hPinvΨ]
    rw [h2, polarForm_upperQuad_single]
  -- Filtered set ⊆ ker Res, and |ker Res| * 2^(d*(d-1)/2) = |UpperIdx M → 𝔽₂|!
  have hsub : (Finset.univ.filter fun c : UpperIdx M → ZMod 2 =>
      ∀ x y : Fin d → ZMod 2, polarForm (fun u => upperQuad c (Ψ u)) x y = 0) ⊆
      Finset.univ.filter (fun c => c ∈ LinearMap.ker Res) := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mpr ?_⟩
    funext p
    exact (Finset.mem_filter.mp hc).2 (Pi.single p.1.1 1) (Pi.single p.1.2 1)
  have hker_card : (Finset.univ.filter (fun c => c ∈ LinearMap.ker Res)).card *
      2 ^ (d * (d - 1) / 2) = Fintype.card (UpperIdx M → ZMod 2) := by
    have h1 : (Finset.univ.filter (fun c => c ∈ LinearMap.ker Res)).card =
        Fintype.card (LinearMap.ker Res) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1]
    have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Res)
    have h3 : Fintype.card (UpperIdx M → ZMod 2) = 2 ^ Module.finrank (ZMod 2) (UpperIdx M → ZMod 2) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card]
    have hrn := LinearMap.finrank_range_add_finrank_ker Res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, card_upperIdx] at hrn
    simp only [ZMod.card] at h2
    rw [h2, ← pow_add, add_comm, hrn, h3]
  calc (Finset.univ.filter fun c : UpperIdx M → ZMod 2 =>
          ∀ x y : Fin d → ZMod 2, polarForm (fun u => upperQuad c (Ψ u)) x y = 0).card *
        2 ^ (d * (d - 1) / 2)
      ≤ (Finset.univ.filter (fun c => c ∈ LinearMap.ker Res)).card * 2 ^ (d * (d - 1) / 2) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = Fintype.card (UpperIdx M → ZMod 2) := hker_card

/-- Helper: full-rank left/right submatrix multiplication `X ↦ L * X * S` is injective. -/
private lemma matMulLeftRight_injective {n k : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin k) (Fin n) (ZMod 2))
    (hL : Matrix.rank L = k) (hS : Matrix.rank S = k) :
    Function.Injective (fun X : Matrix (Fin k) (Fin k) (ZMod 2) => L * X * S) := by
  have hL_inj : Function.Injective L.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hrk : Module.finrank (ZMod 2) (LinearMap.range L.mulVecLin) = k := hL
    omega
  have hST_inj : Function.Injective Sᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hrk : Module.finrank (ZMod 2) (LinearMap.range Sᵀ.mulVecLin) = k := by
      change Matrix.rank Sᵀ = k; rw [Matrix.rank_transpose]; exact hS
    omega
  intro X₁ X₂ hEq
  set D := X₁ - X₂
  have hM0 : L * (D * S) = 0 := by
    rw [← Matrix.mul_assoc]
    have h2 : L * X₁ * S - L * X₂ * S = 0 := sub_eq_zero.mpr hEq
    simpa [D, Matrix.mul_sub, Matrix.sub_mul] using h2
  have hDS0 : D * S = 0 := by
    ext a c
    have hcol : L.mulVecLin (fun a' => (D * S) a' c) = 0 := by
      funext r
      have := congrFun (congrFun hM0 r) c
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using this
    have hv0 : (fun a' => (D * S) a' c) = 0 := hL_inj (by rwa [map_zero])
    exact congrFun hv0 a
  have hD0 : D = 0 := by
    ext r b
    have hrow : Sᵀ.mulVecLin (fun b' => D r b') = 0 := by
      funext c
      change dotProduct (fun x => S x c) (fun b' => D r b') = 0
      have hcomm : dotProduct (fun x => S x c) (fun b' => D r b') = (D * S) r c := by
        rw [Matrix.mul_apply, dotProduct]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, hDS0, Matrix.zero_apply]
    have hv0 : (fun b' => D r b') = 0 := hST_inj (by rwa [map_zero])
    exact congrFun hv0 b
  exact sub_eq_zero.mp hD0

/-- **[FRONTIER B WALL 3 — Delocalized Separated `(A, B)` Quartic Against ALL Submatrix Embeddings]:**
Whenever `2 * k * n < k * k * (k * k - 1) / 2` (asymptotically `k ≳ (4n)^{1/3}`), there EXISTS
a single quadratic form `q* : Mat_n → 𝔽₂` (`IsDegLe 2 q*`) such that the separated `(A, B)`
quartic `q*(A) * q*(B)` retains **EXACT ALGEBRAIC DEGREE `4`** (`¬ IsDegLe 3`) under **EVERY**
full-rank `k × k` submatrix embedding `A = L * X * S, B = T * Y * R` (`rank L = rank S = rank T = rank R = k`)! -/
theorem exists_delocalized_separated_quartic_resisting_submatrix_mm {n k : ℕ}
    (hkn : 2 * k * n < k * k * (k * k - 1) / 2) :
    ∃ q : Matrix (Fin n) (Fin n) (ZMod 2) → ZMod 2,
      IsDegLe 2 q ∧
      ∀ (L T : Matrix (Fin n) (Fin k) (ZMod 2))
        (S R : Matrix (Fin k) (Fin n) (ZMod 2)),
        Matrix.rank L = k → Matrix.rank S = k →
        Matrix.rank T = k → Matrix.rank R = k →
        ¬ IsDegLe 3 (fun p : Matrix (Fin k) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin k) (ZMod 2) =>
          q (L * p.1 * S) * q (T * p.2 * R)) := by
  classical
  let M := n * n
  let Cspace := UpperIdx M → ZMod 2
  let Pspace := Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2)
  let GoodPairs : Finset Pspace :=
    Finset.univ.filter fun p => Matrix.rank p.1 = k ∧ Matrix.rank p.2 = k
  let embedOf : Pspace → (Fin (k * k) → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) := fun p =>
    { toFun := fun x => matFlattenEquiv n (p.1 * (matFlattenEquiv k).symm x * p.2)
      map_add' := fun x₁ x₂ => by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun s x => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hembed_inj : ∀ p ∈ GoodPairs, Function.Injective (embedOf p) := by
    intro p hp x₁ x₂ hEq
    have hmem := (Finset.mem_filter.mp hp).2
    have h1 : p.1 * (matFlattenEquiv k).symm x₁ * p.2 = p.1 * (matFlattenEquiv k).symm x₂ * p.2 :=
      (matFlattenEquiv n).injective hEq
    exact (matFlattenEquiv k).symm.injective (matMulLeftRight_injective p.1 p.2 hmem.1 hmem.2 h1)
  let badOf : Pspace → Finset Cspace := fun p =>
    Finset.univ.filter fun c : Cspace =>
      ∀ x y : Fin (k * k) → ZMod 2, polarForm (fun u => upperQuad c (embedOf p u)) x y = 0
  have hPspace_card : Fintype.card Pspace = 2 ^ (2 * k * n) := by
    have h1 : Fintype.card (Matrix (Fin n) (Fin k) (ZMod 2)) = 2 ^ (n * k) := by
      rw [Fintype.card_congr (matRectFlattenEquiv n k).toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have h2 : Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (k * n) := by
      rw [Fintype.card_congr (matRectFlattenEquiv k n).toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    simp only [Pspace, Fintype.card_prod, h1, h2, ← pow_add]
    congr 1; ring
  have hGood_le : GoodPairs.card ≤ 2 ^ (2 * k * n) := by
    calc GoodPairs.card ≤ (Finset.univ : Finset Pspace).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card Pspace := Finset.card_univ
      _ = 2 ^ (2 * k * n) := hPspace_card
  have hC_pos : 0 < Fintype.card Cspace := Fintype.card_pos_iff.mpr ⟨0⟩
  have hsum_lt : (∑ p ∈ GoodPairs, (badOf p).card) < Fintype.card Cspace := by
    have hmul : (∑ p ∈ GoodPairs, (badOf p).card) * 2 ^ (k * k * (k * k - 1) / 2) <
        Fintype.card Cspace * 2 ^ (k * k * (k * k - 1) / 2) := by
      calc (∑ p ∈ GoodPairs, (badOf p).card) * 2 ^ (k * k * (k * k - 1) / 2)
          = ∑ p ∈ GoodPairs, (badOf p).card * 2 ^ (k * k * (k * k - 1) / 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ _p ∈ GoodPairs, Fintype.card Cspace :=
            Finset.sum_le_sum fun p hp => card_upperQuad_isotropic_on_inj_map (embedOf p) (hembed_inj p hp)
        _ = GoodPairs.card * Fintype.card Cspace := by simp
        _ ≤ 2 ^ (2 * k * n) * Fintype.card Cspace := Nat.mul_le_mul_right _ hGood_le
        _ < 2 ^ (k * k * (k * k - 1) / 2) * Fintype.card Cspace :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) hkn) hC_pos
        _ = Fintype.card Cspace * 2 ^ (k * k * (k * k - 1) / 2) := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hunion_lt : (GoodPairs.biUnion badOf).card < (Finset.univ : Finset Cspace).card := by
    calc (GoodPairs.biUnion badOf).card ≤ ∑ p ∈ GoodPairs, (badOf p).card := Finset.card_biUnion_le
      _ < Fintype.card Cspace := hsum_lt
      _ = (Finset.univ : Finset Cspace).card := Finset.card_univ.symm
  obtain ⟨cStar, _, hcNotBad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨fun A => upperQuad cStar (matFlattenEquiv n A),
          isDegLe_comp_linear (f := upperQuad cStar) (matFlattenEquiv n).toLinearMap (upperQuad_isDegLe_two cStar), ?_⟩
  intro L T S R hL hS hT hR
  have hnoniso : ∀ (U : Matrix (Fin n) (Fin k) (ZMod 2)) (V : Matrix (Fin k) (Fin n) (ZMod 2)),
      Matrix.rank U = k → Matrix.rank V = k →
      ∃ X₁ X₂ : Matrix (Fin k) (Fin k) (ZMod 2),
        polarForm (fun X => upperQuad cStar (matFlattenEquiv n (U * X * V))) X₁ X₂ ≠ 0 := by
    intro U V hU hV
    have hmemG : (U, V) ∈ GoodPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, hV⟩
    have hnot : cStar ∉ badOf (U, V) := fun h => hcNotBad (Finset.mem_biUnion.mpr ⟨(U, V), hmemG, h⟩)
    simp only [badOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    rcases hnot with ⟨u₁, u₂, hne⟩
    refine ⟨(matFlattenEquiv k).symm u₁, (matFlattenEquiv k).symm u₂, ?_⟩
    have heq : polarForm (fun X => upperQuad cStar (matFlattenEquiv n (U * X * V)))
        ((matFlattenEquiv k).symm u₁) ((matFlattenEquiv k).symm u₂) =
        polarForm (fun u => upperQuad cStar (embedOf (U, V) u)) u₁ u₂ := by
      simp only [polarForm, embedOf, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zero,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul]
    rwa [heq]
  exact sep_prod_not_isDegLe_three
    (f := fun X => upperQuad cStar (matFlattenEquiv n (L * X * S)))
    (g := fun Y => upperQuad cStar (matFlattenEquiv n (T * Y * R)))
    (hnoniso L S hL hS) (hnoniso T R hT hR)

end RhoFloor.Frontier.Track12
