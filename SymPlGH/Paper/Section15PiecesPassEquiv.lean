module

public import SymPlGH.Paper.Section15PiecesHomBlocks
public import SymPlGH.Paper.Section15PiecesCentralSeparation

/-!
# Changing coordinates for right module maps

For Lemma 15.72(i), conjugating by the passage identifies operators on the numbered
wire with matrices in the order used for right-linear blocks. This preserves the trace
and the product, and preserves the adjoint when the passage is unitary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker Matrix

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- Conjugate by the passage from `Λ × Y` to `Y × Λ`. -/
def passMatrix (P : RefPassage Λ Y ℂ) :
    Matrix (Λ × Y) (Λ × Y) ℂ ≃ₗ[ℂ] Matrix (Y × Λ) (Y × Λ) ℂ where
  toFun T := P.c * T * P.cinv
  invFun T := P.cinv * T * P.c
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv T := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul, Matrix.mul_assoc,
      P.cinv_c, Matrix.mul_one]
  right_inv T := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul, Matrix.mul_assoc,
      P.c_cinv, Matrix.mul_one]

theorem passMatrix_apply (P : RefPassage Λ Y ℂ) (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    passMatrix P T = P.c * T * P.cinv := rfl

theorem passMatrix_mul (P : RefPassage Λ Y ℂ) (T U : Matrix (Λ × Y) (Λ × Y) ℂ) :
    passMatrix P (T * U) = passMatrix P T * passMatrix P U := by
  simp only [passMatrix_apply]
  rw [Matrix.mul_assoc _ P.cinv (P.c * U * P.cinv), ← Matrix.mul_assoc P.cinv,
    ← Matrix.mul_assoc P.cinv, P.cinv_c, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem passMatrix_adj (P : RefPassage Λ Y ℂ) (hU : P.cinv = P.cᴴ)
    (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    passMatrix P Tᴴ = (passMatrix P T)ᴴ := by
  simp only [passMatrix_apply, hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem passMatrix_trace (P : RefPassage Λ Y ℂ) (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    Matrix.trace (passMatrix P T) = Matrix.trace T := by
  rw [passMatrix_apply, Matrix.trace_mul_cycle, P.cinv_c, Matrix.one_mul]

/-- The right action becomes ordinary right multiplication on the last factor. -/
theorem passMatrix_act (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ) (z : Λ → ℂ) :
    passMatrix P (SymPlGH.Evaluation.Odd.Record.passRightAct A P z) = (1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z :=
  (passMatrix P).apply_symm_apply _

/-- Right linearity in block coordinates is commutation with the original right action. -/
theorem passMatrix_rightLinear (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ)
    (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    RightLinearBlocks A (passMatrix P T) ↔
      ∀ z, T * SymPlGH.Evaluation.Odd.Record.passRightAct A P z = SymPlGH.Evaluation.Odd.Record.passRightAct A P z * T := by
  unfold RightLinearBlocks
  apply forall_congr'
  intro z
  rw [← passMatrix_act A P z, ← passMatrix_mul, ← passMatrix_mul, (passMatrix P).injective.eq_iff]

end SymPlGH.Paper.Section15Steps
