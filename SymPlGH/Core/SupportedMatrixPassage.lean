module

public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# Restricting a passage to a supported cable

A natural projection can be placed on either side of a carrier
passage. A unitary passage therefore restricts to a partial
isometry between the two placements of the projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V Y : Type*} [Fintype U] [Fintype Y] [DecidableEq Y]

local notation "I" => (1 : Matrix Y Y ℂ)

/-- The carrier passage with its cable output projected. -/
def projectedMatrixPassage (P : Matrix U U ℂ) (pass : Matrix (Y × U) (U × Y) ℂ) :
    Matrix (Y × U) (U × Y) ℂ :=
  (I ⊗ₖ P) * pass

/-- The restricted passage has the source and target support
projections as its two projections. -/
theorem projectedMatrixPassage_projections [DecidableEq U]
    (P : Matrix U U ℂ) (pass : Matrix (Y × U) (U × Y) ℂ)
    (natural : MatrixPassNatural pass pass P) (adjoint : Pᴴ = P) (idempotent : P * P = P)
    (sourceUnit : passᴴ * pass = 1) (targetUnit : pass * passᴴ = 1) :
    (projectedMatrixPassage P pass)ᴴ * projectedMatrixPassage P pass = P ⊗ₖ I ∧
      projectedMatrixPassage P pass * (projectedMatrixPassage P pass)ᴴ = I ⊗ₖ P := by
  let Q := I ⊗ₖ P
  have adjQ : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adjoint]
  have idemQ : Q * Q = Q := by dsimp only [Q]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, idempotent]
  have transfer : Q * pass = pass * (P ⊗ₖ I) := natural.symm
  change ((Q * pass)ᴴ * (Q * pass) = _) ∧ ((Q * pass) * (Q * pass)ᴴ = _)
  rw [Matrix.conjTranspose_mul, adjQ]
  constructor
  · calc
      _ = passᴴ * ((Q * Q) * pass) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [idemQ, transfer, ← Matrix.mul_assoc, sourceUnit, Matrix.one_mul]
  · calc
      _ = Q * (pass * passᴴ) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [targetUnit, Matrix.mul_one, idemQ]

variable [Fintype V]

/-- A natural map supported on its input and output projections
remains natural for the restricted passages. -/
theorem MatrixPassNatural.projected_passage
    {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (natural : MatrixPassNatural source target M)
    (P : Matrix U U ℂ) (Q : Matrix V V ℂ)
    (fromSupport : M * P = M) (toSupport : Q * M = M) :
    MatrixPassNatural (projectedMatrixPassage P source) (projectedMatrixPassage Q target) M := by
  unfold MatrixPassNatural at natural ⊢
  unfold projectedMatrixPassage
  calc
    _ = (I ⊗ₖ Q) * (((I ⊗ₖ M) * source)) := by rw [Matrix.mul_assoc, natural]
    _ = (I ⊗ₖ M) * source := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, toSupport]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, fromSupport]

end SymPlGH.CopyPartition
