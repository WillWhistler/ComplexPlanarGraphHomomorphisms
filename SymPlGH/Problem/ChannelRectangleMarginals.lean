module

public import SymPlGH.Problem.Actual.ActualAdjacentGramsFinite
public import SymPlGH.Problem.ChannelRectanglePartialTrace

/-!
# One-port Grams read from the same four-port graph

Tracing one side computes the opposite marginal without any new
labels. Reflection gives the other marginal. Thus an actual
four-port Gram suffices for both projected objects of its channel.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH
open scoped Matrix Classical

variable {C : Type} [Fintype C]

private theorem channelSourceMarginal_gram {Z : Type} [Fintype Z]
    (U : Matrix (C × C) Z ℂ) :
    channelSourceMarginal (adjacentChoiOperator (U * Uᴴ)) =
      adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ := by
  ext i j
  simp only [channelSourceMarginal, adjacentChoiOperator, adjacentLeftFactor,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

private theorem channelTargetMarginal_gram {Z : Type} [Fintype Z]
    (U : Matrix (C × C) Z ℂ) :
    channelSourceMarginal (adjacentChoiOperator (U * Uᴴ))ᵀ =
      adjacentRightFactor U * (adjacentRightFactor U)ᴴ := by
  ext i j
  simp only [channelSourceMarginal, adjacentChoiOperator, adjacentRightFactor,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.transpose_apply]

/-- Finite actual binary type gives finitely many trace-one
adjacent Grams with an ordered graph witness. -/
theorem finite_normalizedGraphAdjacentGrams_of_fourPorts
    [DecidableEq C] (tables : Set (Matrix C C ℂ))
    (conjugate : ∀ W ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, W.map star = (c : ℂ) • Z)
    (finite : (projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (grams : Set (Matrix (C × C) (C × C) ℂ))
    (normalized : ∀ R ∈ grams, R.trace = 1)
    (actual : ∀ R ∈ grams, ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (C × C) Z ℂ),
      R = U * Uᴴ ∧ PlanarChoiGraphValue tables (adjacentChoiOperator R)) :
    grams.Finite := by
  apply finite_normalizedGraphAdjacentGrams tables conjugate finite grams normalized
  intro R hR
  obtain ⟨Z,fZ,U,rfl,h⟩ := actual R hR
  have L := h.rectangular.source_marginal
  have R := h.rectangular.transpose.source_marginal
  rw [channelSourceMarginal_gram] at L
  rw [channelTargetMarginal_gram] at R
  exact ⟨Z,fZ,U,rfl,L,R,h⟩

end SymPlGH
