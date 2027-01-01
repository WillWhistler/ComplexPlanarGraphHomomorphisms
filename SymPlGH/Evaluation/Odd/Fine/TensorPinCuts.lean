module

public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices

/-!
# The pin blocks of the tensor rule and their orthogonality (Section 15)

Lemma 15.17 (the tensor rule of the reading at the last pair of slots: the reading of `g ⊗ h` is the
left tensor rule of `h` through the passage past the first word after the right tensor rule of `g`), Section 15.

For pin-diagonal `g` (first factor) and `h` (second factor) and a magic passage `c` past the first word, the block at
`τ` of `ltensorMat c h * rtensorMat g Z` is `(Σ_x u_(x τ) ⊗ h_x)(g_τ ⊗ 1)` (`pointBlock_tensorRule`). When these blocks
are self-adjoint, two of them multiply to zero

* if the blocks of the first factor do (`tensorRule_block_mul_eq_zero_left`), or
* if every term `u_(x τ)ᴴ u_(y τ')` or `h_xᴴ h_y` vanishes (`tensorRule_block_mul_eq_zero_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- The left factor `Σ_x u_(x τ) ⊗ h_x` of the block of the tensor rule. -/
def tensorRuleLeft (c : Matrix (Z × X) (X × Z) ℂ) (h : Matrix (X × Y') (X × Y) ℂ) (τ : X) :
    Matrix (Z × Y') (Z × Y) ℂ :=
  ∑ x, passageBlock c x τ ⊗ₖ pointBlock x h

/-- **The block of the tensor rule at a pin** through a magic passage, for pin-diagonal factors. -/
theorem pointBlock_tensorRule {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {h : Matrix (X × Y') (X × Y) ℂ} (hh : ∀ x x' u w, x ≠ x' → h (x, u) (x', w) = 0)
    (g : Matrix (X × Z) (X × Z') ℂ) (τ : X) :
    pointBlock τ (ltensorMat c h * rtensorMat g Y) =
      tensorRuleLeft c h τ * (pointBlock τ g ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hr : RowCut τ (ltensorMat c h) := fun a x b hx => ltensorMat_pinDiag_of_magic hc hh τ x a b (Ne.symm hx)
  rw [pointBlock_mul_of_rowCut hr, pointBlock_ltensorMat_of_magic hc hh, pointBlock_rtensorMat]
  rfl

/-- **Orthogonality from the first factor.** -/
theorem tensorRule_block_mul_eq_zero_left {A A' : Matrix (Z × Y) (Z × Y) ℂ} {L L' : Matrix (Z × Y) (Z × Y) ℂ}
    {g g' : Matrix Z Z ℂ} (hA : A = L * (g ⊗ₖ (1 : Matrix Y Y ℂ))) (hA' : A' = L' * (g' ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hherm' : A'ᴴ = A') (hg : g * g'ᴴ = 0) : A * A' = 0 := by
  rw [← hherm', hA, hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc (g ⊗ₖ _), ← Matrix.mul_kronecker_mul, hg, Matrix.zero_kronecker,
    Matrix.zero_mul, Matrix.mul_zero]

/-- **Orthogonality from the second factor.** -/
theorem tensorRule_block_mul_eq_zero_right {c : Matrix (Z × X) (X × Z) ℂ} {h : Matrix (X × Y) (X × Y) ℂ}
    {A A' : Matrix (Z × Y) (Z × Y) ℂ} {g g' : Matrix Z Z ℂ} {τ τ' : X}
    (hA : A = tensorRuleLeft c h τ * (g ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hA' : A' = tensorRuleLeft c h τ' * (g' ⊗ₖ (1 : Matrix Y Y ℂ))) (hherm : Aᴴ = A)
    (hterm : ∀ x y, (passageBlock c x τ)ᴴ * passageBlock c y τ' = 0 ∨ (pointBlock x h)ᴴ * pointBlock y h = 0) :
    A * A' = 0 := by
  have hmid : (tensorRuleLeft c h τ)ᴴ * tensorRuleLeft c h τ' = 0 := by
    unfold tensorRuleLeft
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rcases hterm x y with h0 | h0
    · rw [h0, Matrix.zero_kronecker]
    · rw [h0, Matrix.kronecker_zero]
  rw [← hherm, hA, hA', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tensorRuleLeft c h τ)ᴴ,
    hmid, Matrix.zero_mul, Matrix.mul_zero]

end SymPlGH.Evaluation.Odd.Fine
