module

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
  rw [allWires_to19] <;> rfl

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
    change Track19.f2DerivIter v f x = 0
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
    simpa only [wireZ2_to19] using (degree_iff 2 _).mp (hdeg2 i)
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

end RhoFloor.Frontier.Track12Track19
