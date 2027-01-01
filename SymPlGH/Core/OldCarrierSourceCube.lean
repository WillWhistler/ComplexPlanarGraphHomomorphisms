module

public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# Turning the source cube at the physical strand

The physical passage of an old carrier is the inverse of the
one used in its source cube. Reading that inverse on the open
carrier ports interchanges the source labels of the two host
passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {I O D : Type*} [Fintype I] [Fintype O] [Fintype D]
  [DecidableEq I] [DecidableEq O] [DecidableEq D]

/-- The two ordered paths of the source cube, with the source
crossing changing from `S` to `T` through the old carrier. -/
def OldCarrierSourceCube
    (A : Matrix (I × D) (D × I) ℂ) (W : Matrix (D × O) (O × D) ℂ)
    (S T : Matrix (I × O) (O × I) ℂ) : Prop :=
  successiveCablePassage Aᴴ W * (S ⊗ₖ (1 : Matrix D D ℂ)) =
    ((1 : Matrix D D ℂ) ⊗ₖ T) * successiveCablePassage W Aᴴ

/-- The original source cube gives the opposite-strand slide
before cabling the physical host. The input host sees `T`, and
the output host sees `S`. -/
theorem OldCarrierSourceCube.slide
    {A : Matrix (I × D) (D × I) ℂ} {W : Matrix (D × O) (O × D) ℂ}
    {S T : Matrix (I × O) (O × I) ℂ}
    (cube : OldCarrierSourceCube A W S T) (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1) :
    successiveCarrierPassage S W * ((1 : Matrix O O ℂ) ⊗ₖ A) =
      (A ⊗ₖ (1 : Matrix O O ℂ)) * successiveCarrierPassage W T := by
  let row := Equiv.prodAssoc D I O
  let col := (Equiv.prodAssoc O I D).symm
  let idD := (1 : Matrix D D ℂ)
  let idO := (1 : Matrix O O ℂ)
  have left :
      (successiveCablePassage Aᴴ W * (S ⊗ₖ idD)).submatrix row col =
        (Aᴴ ⊗ₖ idO) * successiveCarrierPassage S W := by
    rw [successiveCablePassage_eq_placements, Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv _ _ row (Equiv.prodAssoc I D O) col,
      ← Matrix.submatrix_mul_equiv _ _ (Equiv.prodAssoc I D O) (Equiv.prodAssoc I O D).symm col]
    simp only [successiveCarrierPassage, successiveCablePassage_adjoint_eq_placements,
      Matrix.conjTranspose_conjTranspose, Matrix.submatrix_submatrix]
    rfl
  have right :
      ((idD ⊗ₖ T) * successiveCablePassage W Aᴴ).submatrix row col =
        successiveCarrierPassage W T * (idO ⊗ₖ Aᴴ) := by
    rw [successiveCablePassage_eq_placements, ← Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv _ _ row (Equiv.refl (O × (D × I))) col,
      ← Matrix.submatrix_mul_equiv _ _ row (Equiv.refl (D × (O × I))) (Equiv.refl (O × (D × I)))]
    simp only [successiveCarrierPassage, successiveCablePassage_adjoint_eq_placements,
      Matrix.conjTranspose_conjTranspose, Matrix.submatrix_submatrix]
    rfl
  unfold OldCarrierSourceCube at cube
  have compared := congrArg (fun M : Matrix (D × (I × O)) ((O × I) × D) ℂ =>
    M.submatrix row col) cube
  change (successiveCablePassage Aᴴ W * (S ⊗ₖ idD)).submatrix row col =
    ((idD ⊗ₖ T) * successiveCablePassage W Aᴴ).submatrix row col at compared
  rw [left, right] at compared
  change successiveCarrierPassage S W * (idO ⊗ₖ A) = (A ⊗ₖ idO) * successiveCarrierPassage W T
  calc
    _ = (A ⊗ₖ idO) * ((Aᴴ ⊗ₖ idO) * successiveCarrierPassage S W) * (idO ⊗ₖ A) := by
      rw [← Matrix.mul_assoc (A ⊗ₖ idO), ← Matrix.mul_kronecker_mul, coiso]
      simp [idO]
    _ = _ := by
      rw [compared, Matrix.mul_assoc (A ⊗ₖ idO), Matrix.mul_assoc (successiveCarrierPassage W T),
        ← Matrix.mul_kronecker_mul, iso]
      simp [idO]

end SymPlGH.CopyPartition
