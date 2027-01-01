module

public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage

/-!
# The passage of the matching cut read in a chart of a physical host (Section 15)

Section 15 (`C` is the fine host `C_0` with its product, and the passages of `P` and `Q`
through `C` are the cut cables through `eWWᵛe`; every structural map lifts to the transported objects,
naturally for the passages through `W` and `Wᵛ`).

A physical host with coordinates `H` carries a product `μ`, a unit `η`, grade projections `Π_g` and a symmetry `τ`;
an isometric chart `χ : H → ι × ι` of a cut of the host reads them as the product, the unit, the grade projections
and the super flip of `C = Matrix ι ι` (`CutHostChart`). A unitary passage of the host through a letter `Y` keeping the
cut and natural for the four maps (`CutHostChart.Passage`) compresses to a passage of `C` through `Y`
(`CutHostChart.Passage.cutPassage`): unitary since the passage keeps the range of the chart, and natural for the
structure of `C` since the compressions of natural passages are natural for the compressed maps
(`passCompress_natural`, `passCompress_natural_target`), the compression of the cable being the cable of the
compressions (`passCompress_successive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

variable (A : SuperCutAlgebra) (H : Type) [Fintype H] [DecidableEq H]

/-- **A chart of the matching cut in a physical host**: the structure maps of the host, read by an isometric
chart of a cut of the host as those of `C`. -/
structure CutHostChart where
  μ : Matrix H (H × H) ℂ
  η : Matrix H Unit ℂ
  proj : A.G → Matrix H H ℂ
  τ : Matrix (H × H) (H × H) ℂ
  χ : Matrix H (A.ι × A.ι) ℂ
  iso : χᴴ * χ = 1
  read_mul : χᴴ * μ * (χ ⊗ₖ χ) = mulC A
  read_unit : χᴴ * η = unitC A
  read_proj : ∀ g, χᴴ * proj g * χ = flatMat A (A.gradeProj g)
  read_flip : (χ ⊗ₖ χ)ᴴ * τ * (χ ⊗ₖ χ) = flipC A

namespace CutHostChart

variable {A H} (K : CutHostChart A H)

/-- The Kronecker square of the chart isometry is an isometry. -/
theorem iso₂ : (K.χ ⊗ₖ K.χ)ᴴ * (K.χ ⊗ₖ K.χ) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, K.iso, one_kronecker_one]

/-- The range projection of the Kronecker square of the chart is the Kronecker square of its range
    projection. -/
theorem range₂ : (K.χ ⊗ₖ K.χ) * (K.χ ⊗ₖ K.χ)ᴴ = (K.χ * K.χᴴ) ⊗ₖ (K.χ * K.χᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

variable (W : Type) [Fintype W] [DecidableEq W]

/-- **A passage of the host through a letter**: unitary, keeping the cut of the chart, and natural for the product,
the unit, the grade projections and the symmetry of the host. -/
structure Passage where
  ρ : Matrix (W × H) (H × W) ℂ
  iso : ρᴴ * ρ = 1
  coiso : ρ * ρᴴ = 1
  keep : MatrixPassNatural ρ ρ (K.χ * K.χᴴ)
  mul : MatrixPassNatural (successiveCablePassage ρ ρ) ρ K.μ
  unit : MatrixPassNatural (unitSwap W) ρ K.η
  proj : ∀ g, MatrixPassNatural ρ ρ (K.proj g)
  flip : MatrixPassNatural (successiveCablePassage ρ ρ) (successiveCablePassage ρ ρ) K.τ

namespace Passage

variable {K W} (P : K.Passage W)

/-- The successive cable of the host passage is natural for the range projection of the squared
    chart. -/
theorem keep₂ : MatrixPassNatural (successiveCablePassage P.ρ P.ρ) (successiveCablePassage P.ρ P.ρ)
    ((K.χ ⊗ₖ K.χ) * (K.χ ⊗ₖ K.χ)ᴴ) := by
  rw [K.range₂]
  exact MatrixPassNatural.kronecker P.keep P.keep

/-- Compressing the successive cable by the squared chart gives the successive cable of the
    compressed passages. -/
theorem compress_cable : passCompress (K.χ ⊗ₖ K.χ) (successiveCablePassage P.ρ P.ρ) =
    successiveCablePassage (passCompress K.χ P.ρ) (passCompress K.χ P.ρ) :=
  passCompress_successive K.χ K.χ P.ρ P.ρ

end Passage

end CutHostChart

end SymPlGH.Evaluation.Odd.Codes
