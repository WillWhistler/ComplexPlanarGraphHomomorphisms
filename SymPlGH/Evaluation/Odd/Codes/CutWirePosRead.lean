module

public import SymPlGH.Evaluation.Odd.Codes.CutWireChartRead

/-!
# The middle cut of `Wᵛ W` at a point as the reading of the middle action of the point (Section 15)

Section 15.

A point `x₀` of the points read beside a word acts on the left of a letter as the point projection beside the
letter (`leftUnitor_pointProj`); moved past a word `Z` by a unitary passage it is the right action of `x₀` through
the passage, beside the letter (`ltensorMat_pointProj`). So the middle cut of the wire algebra at `x₀` is the left
tensor rule of the point projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The point projection beside the empty word, tensored with a letter and moved through the unitors**, is the
point projection beside the letter. -/
theorem leftUnitor_pointProj (x₀ : X) :
    ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Y) * rtensorMat (pointProj x₀ Unit) Y *
      ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Y)ᴴ = pointProj x₀ Y := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.leftUnitorMat, Matrix.conjTranspose_apply, Matrix.of_apply, rtensorMat, pointProj,
    Matrix.diagonal_apply]
  by_cases ha : a = a'
  · subst ha
    by_cases hy : y = y'
    · subst hy
      by_cases h0 : a = x₀
      · subst h0; simp
      · simp [h0]
    · simp [hy, Ne.symm hy]
  · simp [ha]

/-- **A point projection moved past a word by a unitary passage is the right action of the point through the
passage.** -/
theorem ltensorMat_pointProj {c : Matrix (Z × X) (X × Z) ℂ} (h : c * cᴴ = 1) (h' : cᴴ * c = 1) (x₀ : X) :
    ltensorMat c (pointProj x₀ Y) = rtensorMat (passRightAct (copyReg X) (unitaryPass c h h') (Pi.single x₀ 1)) Y := by
  ext ⟨a, z, y⟩ ⟨a', z', y'⟩
  rw [rtensorMat, Matrix.of_apply, passRightAct_copy_single_apply]
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, pointProj, Matrix.diagonal_apply, unitaryPass]
  by_cases hy : y = y'
  · subst hy
    simp [Finset.sum_ite_eq', mul_comm]
  · simp [hy, Ne.symm hy]
