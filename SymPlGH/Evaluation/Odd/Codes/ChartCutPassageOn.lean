module

public import SymPlGH.Evaluation.Odd.Codes.ChartCutPassage

/-!
# The passage of the matching cut from a passage of the host unitary on a range of the chart (Section 15)

Section 15 (the half-passages of the bundles, unitary on the range of the code), Section 15.

A passage of a host through a letter need only be unitary on a range containing the range of the chart: isometric on
`Q ⊗ 1` and coisometric on `1 ⊗ Q` with `Q χ = χ` (`passCompress_unitary_on`). Such a passage keeping the cut and
natural for the structure maps (`CutHostChart.PassageOn`) compresses to a passage of `C` through the letter
(`CutHostChart.PassageOn.cutPassage`), as a unitary one does (`CutHostChart.Passage.cutPassage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace CutHostChart

variable {A : SuperCutAlgebra} {H : Type} [Fintype H] [DecidableEq H] (K : CutHostChart A H)
  (W : Type) [Fintype W] [DecidableEq W]

/-- **A passage of the host through a letter unitary on a range containing the chart**: isometric on `Q ⊗ 1`,
coisometric on `1 ⊗ Q` with `Q χ = χ`, keeping the cut of the chart and natural for the product, the unit, the grade
projections and the symmetry of the host. -/
structure PassageOn where
  ρ : Matrix (W × H) (H × W) ℂ
  Q : Matrix H H ℂ
  range : Q * K.χ = K.χ
  isoOn : ρᴴ * ρ * (Q ⊗ₖ (1 : Matrix W W ℂ)) = Q ⊗ₖ (1 : Matrix W W ℂ)
  coisoOn : ρ * ρᴴ * ((1 : Matrix W W ℂ) ⊗ₖ Q) = (1 : Matrix W W ℂ) ⊗ₖ Q
  keep : MatrixPassNatural ρ ρ (K.χ * K.χᴴ)
  mul : MatrixPassNatural (successiveCablePassage ρ ρ) ρ K.μ
  unit : MatrixPassNatural (unitSwap W) ρ K.η
  proj : ∀ g, MatrixPassNatural ρ ρ (K.proj g)
  flip : MatrixPassNatural (successiveCablePassage ρ ρ) (successiveCablePassage ρ ρ) K.τ

namespace PassageOn

variable {K W} (P : K.PassageOn W)

/-- The successive cable of the host passage is natural for the range projection of the squared
    chart. -/
theorem keep₂ : MatrixPassNatural (successiveCablePassage P.ρ P.ρ) (successiveCablePassage P.ρ P.ρ)
    ((K.χ ⊗ₖ K.χ) * (K.χ ⊗ₖ K.χ)ᴴ) := by
  rw [K.range₂]
  exact MatrixPassNatural.kronecker P.keep P.keep

end PassageOn

end CutHostChart

end SymPlGH.Evaluation.Odd.Codes
