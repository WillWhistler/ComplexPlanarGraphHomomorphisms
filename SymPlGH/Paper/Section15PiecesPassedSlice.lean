module

public import SymPlGH.Paper.Section15PiecesBalancedChart

/-!
# A slice transported through the passage

In passed coordinates a slice acts on the wire and fixes the numbering factor.
Transporting it back preserves products and, for unitary passages, adjoints.
The transported slice is right-linear and agrees on the unit columns with the
slice acting directly on the wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- The action of an unnumbered slice on the numbered wire. -/
def passedSlice (P : RefPassage Λ Y ℂ) :
    Matrix Y Y ℂ →ₗ[ℂ] Matrix (Λ × Y) (Λ × Y) ℂ where
  toFun B := (passMatrix P).symm (B ⊗ₖ (1 : Matrix Λ Λ ℂ))
  map_add' B C := by rw [Matrix.add_kronecker, map_add]
  map_smul' c B := by rw [Matrix.smul_kronecker, map_smul, RingHom.id_apply]

theorem passedSlice_apply (P : RefPassage Λ Y ℂ) (B : Matrix Y Y ℂ) :
    passedSlice P B = P.cinv * (B ⊗ₖ (1 : Matrix Λ Λ ℂ)) * P.c := rfl

theorem passMatrix_passedSlice (P : RefPassage Λ Y ℂ) (B : Matrix Y Y ℂ) :
    passMatrix P (passedSlice P B) = B ⊗ₖ (1 : Matrix Λ Λ ℂ) :=
  (passMatrix P).apply_symm_apply _

theorem passedSlice_one (P : RefPassage Λ Y ℂ) : passedSlice P 1 = 1 :=
  conjugate_one P

theorem passedSlice_mul (P : RefPassage Λ Y ℂ) (B C : Matrix Y Y ℂ) :
    passedSlice P (B * C) = passedSlice P B * passedSlice P C :=
  conjugate_mul P P P B C

theorem passedSlice_adj (P : RefPassage Λ Y ℂ) (hU : P.cinv = P.cᴴ) (B : Matrix Y Y ℂ) :
    passedSlice P Bᴴ = (passedSlice P B)ᴴ := by
  apply (passMatrix P).injective
  rw [passMatrix_adj P hU, passMatrix_passedSlice, passMatrix_passedSlice,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem passedSlice_rightLinear (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ)
    (B : Matrix Y Y ℂ) : RightLin A P P (passedSlice P B) :=
  rightLin_conjugate A P P B

/-- Passing the numbering through a slice leaves its values on `η ⊗ y` unchanged. -/
theorem passedSlice_unitCols (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ)
    (hP : P.PassUnit A) (B : Matrix Y Y ℂ) :
    passedSlice P B * unitCols (Y := Y) A =
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ B) * unitCols (Y := Y) A := by
  refine (conjugate_mul_unitCols A P P hP hP B).trans ?_
  ext ⟨i, y⟩ y'
  simp [Matrix.mul_apply, unitCols, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, mul_comm]

end SymPlGH.Paper.Section15Steps
