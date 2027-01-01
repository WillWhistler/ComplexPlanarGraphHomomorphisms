module

public import SymPlGH.Core.GramComponentIsometry

/-!
# Intertwining and compression of matched Gram top spaces

The rectangular interaction carries each right top vector into
the left top space. Its adjoint gives the reverse inclusion, so
the two orthogonal projectors intertwine the interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Classical Matrix

variable {X Y I J : Type} [Fintype X] [Fintype Y]

private theorem topProjection_sandwich
    (A : Matrix X Y ℂ) (B : Matrix Y X ℂ)
    (left : GramComponentRowSumChart (A * B) I) (right : GramComponentRowSumChart (B * A) J)
    (cap : left.cap = right.cap) :
    left.weightedTopProjection * (A * right.weightedTopProjection) = A * right.weightedTopProjection := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec]
  apply left.weightedTopProjection_eq_self_of_atCap
  rw [← Matrix.mulVec_mulVec v A right.weightedTopProjection]
  let u := right.weightedTopProjection.mulVec v
  change (A * B).mulVec (A.mulVec u) = (left.cap : ℂ) • A.mulVec u
  calc
    _ = A.mulVec ((B * A).mulVec u) := by simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
    _ = _ := by
      have eigen : (B * A).mulVec u = (right.cap : ℂ) • u := right.weightedTopProjection_range_atCap v
      rw [eigen,Matrix.mulVec_smul,cap]

/-- The matrix intertwines the top projections of its two Gram matrices. -/
theorem gramTopProjections_intertwine
    (A : Matrix X Y ℂ) (left : GramComponentRowSumChart (A * Aᴴ) I)
    (right : GramComponentRowSumChart (Aᴴ * A) J) (cap : left.cap = right.cap) :
    left.weightedTopProjection * A = A * right.weightedTopProjection := by
  have reflected := congrArg Matrix.conjTranspose (topProjection_sandwich Aᴴ A right left cap.symm)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    left.weightedTopProjection_adjoint,right.weightedTopProjection_adjoint,Matrix.mul_assoc] at reflected
  exact reflected.symm.trans (topProjection_sandwich A Aᴴ left right cap)

/-- Compression to isometric top columns reads the scalar Gram. -/
theorem compressedGram_of_intertwining [Fintype I] [DecidableEq I]
    (V : Matrix X I ℂ) (W : Matrix Y I ℂ) (D : Matrix X Y ℂ) (top : ℂ)
    (isoV : Vᴴ * V = 1)
    (intertwines : (V * Vᴴ) * D = D * (W * Wᴴ))
    (eigen : (D * Dᴴ) * V = top • V) :
    (Vᴴ * D * W) * (Vᴴ * D * W)ᴴ = top • 1 := by
  have erase : Vᴴ * (V * Vᴴ) = Vᴴ := by rw [← Matrix.mul_assoc, isoV, Matrix.one_mul]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = Vᴴ * (D * (W * Wᴴ)) * Dᴴ * V := by simp only [Matrix.mul_assoc]
    _ = (Vᴴ * (V * Vᴴ)) * ((D * Dᴴ) * V) := by rw [← intertwines]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [erase,eigen,Matrix.mul_smul,isoV]

/-- The compression of the matrix to the top components is invertible. -/
theorem gramTopCompression_isUnit [Fintype I] [DecidableEq I]
    (A : Matrix X Y ℂ) (left : GramComponentRowSumChart (A * Aᴴ) I)
    (right : GramComponentRowSumChart (Aᴴ * A) I) (cap : left.cap = right.cap) :
    IsUnit (left.componentColumnsᴴ * A * right.componentColumns) := by
  have pose := gramTopProjections_intertwine A left right cap
  rw [← left.componentColumns_projector,← right.componentColumns_projector] at pose
  have product := compressedGram_of_intertwining left.componentColumns right.componentColumns A
    (left.cap : ℂ) left.componentColumns_isometry pose left.gram_mul_componentColumns
  refine isUnit_of_mul_isUnit_left (y := (left.componentColumnsᴴ * A * right.componentColumns)ᴴ) ?_
  rw [product,← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr left.positiveCap.ne')).map
    (algebraMap ℂ (Matrix I I ℂ))

end SymPlGH.Core
