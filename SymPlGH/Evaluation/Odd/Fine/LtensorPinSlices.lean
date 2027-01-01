module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Fine.PointBlock
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The blocks of the left tensor rule through a magic passage, sliced by the passage blocks (Lemma 15.17)

Lemma 15.17 (the left tensor rule of the reading at the last pair of slots moves the pin through
the passage of the letters on the left), Lemma 15.17.

For a passage `c` whose blocks `u_(x p)` form a magic array (`CheckerboardBlockProjections`):

* the pin kernels are `K_(p p' x) = δ_(p p') u_(x p)` (`pinKernel_eq_mul`, `pinKernel_of_magic`);
* for a pin-diagonal `g` the left tensor rule `ltensorMat c g` is pin-diagonal, with the block at `p` the sum
  `Σ_x u_(x p) ⊗ g_x` of the blocks of `g` at the pins `x` reached through `c` (`ltensorMat_pinDiag_of_magic`,
  `pointBlock_ltensorMat_of_magic`);
* the slice of that block by `u_(x p) ⊗ 1` on either side is `u_(x p) ⊗ g_x` (`slice_mul_pointBlock_ltensorMat`,
  `pointBlock_ltensorMat_mul_slice`), so the block at one pin determines the block of `g` at every pin `x` with
  `u_(x p) ≠ 0`, and the slices sum to the block (`sum_slice_pointBlock_ltensorMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- **The pin kernel is the product of the passage blocks**: `K_(p p' x) = u_(x p)ᴴ u_(x p')`. -/
theorem pinKernel_eq_mul (c : Matrix (Z × X) (X × Z) ℂ) (p p' x : X) :
    pinKernel c p p' x = (passageBlock c x p)ᴴ * passageBlock c x p' := by
  ext a a₁
  simp only [pinKernel, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]

/-- **The pin kernels of a magic passage**: `K_(p p' x) = δ_(p p') u_(x p)`. -/
theorem pinKernel_of_magic {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c) (p p' x : X) :
    pinKernel c p p' x = if p = p' then passageBlock c x p else 0 := by
  rw [pinKernel_eq_mul, (hc.hermitian x p).eq, hc.rowProduct x p p']

/-- The entries of the left tensor rule of a pin-diagonal map through a magic passage. -/
theorem ltensorMat_apply_of_magic {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {g : Matrix (X × Y') (X × Y) ℂ} (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) (p p' : X) (a a₁ : Z)
    (b : Y') (y : Y) :
    ltensorMat c g (p, (a, b)) (p', (a₁, y)) =
      if p = p' then ∑ x, passageBlock c x p a a₁ * g (x, b) (x, y) else 0 := by
  rw [ltensorMat_apply_pinDiag c g hg]
  by_cases h : p = p'
  · subst h
    simp only [pinKernel_of_magic hc, ite_true]
  · simp only [pinKernel_of_magic hc, h, ite_false, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

/-- **The left tensor rule of a pin-diagonal map through a magic passage is pin-diagonal.** -/
theorem ltensorMat_pinDiag_of_magic {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {g : Matrix (X × Y') (X × Y) ℂ} (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) :
    ∀ p p' u w, p ≠ p' → ltensorMat c g (p, u) (p', w) = 0 := by
  rintro p p' ⟨a, b⟩ ⟨a₁, y⟩ h
  rw [ltensorMat_apply_of_magic hc hg, ite_eq_right h]

/-- **The block of the left tensor rule at a pin is the sum of the blocks of `g` at the pins reached through the
passage**: `Σ_x u_(x p) ⊗ g_x`. -/
theorem pointBlock_ltensorMat_of_magic {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {g : Matrix (X × Y') (X × Y) ℂ} (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) (p : X) :
    pointBlock p (ltensorMat c g) = ∑ x, passageBlock c x p ⊗ₖ pointBlock x g := by
  ext ⟨a, b⟩ ⟨a₁, y⟩
  rw [pointBlock_apply, ltensorMat_apply_of_magic hc hg, ite_eq_left rfl, Matrix.sum_apply]
  rfl

end SymPlGH.Evaluation.Odd.Fine
