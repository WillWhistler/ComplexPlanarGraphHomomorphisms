module

public import SymPlGH.Evaluation.Odd.Codes.ChartCutPassage

/-!
# A chart of the matching cut from a chart of the host into a wire algebra (Section 15)

Section 15 (`C` is the fine host `C_0` with its product, with `S := eF_A(V)` and
`C := S Sᵛ`).

Let a wire algebra in coordinates `M` carry a product `m`, a unit `u`, grade projections `p_g` and a flip `t`, and let
an isometry `F : ι × ι → M` read its cut as `C = Matrix ι ι`: `Fᴴ m (F ⊗ F) = mulC`, `Fᴴ u = unitC`,
`Fᴴ p_g F = flatMat (gradeProj g)` and `(F ⊗ F)ᴴ t (F ⊗ F) = flipC`. A chart `I : H → M` of a physical host whose range
is the cut, `I Iᴴ = F Fᴴ`, and which carries the product, the unit (into the cut), the grade projections and the
symmetry of the host to those of the wire algebra, gives the chart `χ = Iᴴ F` of the matching cut in the host
(`CutHostChart.ofCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

variable {A : SuperCutAlgebra} {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]

/-- An isometry composed with its range projection is itself. -/
theorem isometry_range_mul {F : Matrix M (A.ι × A.ι) ℂ} (hF : Fᴴ * F = 1) : F * Fᴴ * F = F := by
  rw [Matrix.mul_assoc, hF, Matrix.mul_one]

/-- **The chart of the matching cut from a chart of the host into a wire algebra whose cut is read as `C`**:
`χ = Iᴴ F`, for a chart `I : H → M` with range the cut `F Fᴴ`, natural for the product, unit, grade projections and
symmetry. -/
def CutHostChart.ofCut (μ : Matrix H (H × H) ℂ) (η : Matrix H Unit ℂ) (proj : A.G → Matrix H H ℂ)
    (τ : Matrix (H × H) (H × H) ℂ) (I : Matrix M H ℂ) (F : Matrix M (A.ι × A.ι) ℂ)
    (mE : Matrix M (M × M) ℂ) (uE : Matrix M Unit ℂ) (pE : A.G → Matrix M M ℂ) (tE : Matrix (M × M) (M × M) ℂ)
    (hF : Fᴴ * F = 1) (hI : I * Iᴴ = F * Fᴴ) (hmul : mE * (I ⊗ₖ I) = I * μ) (hunit : I * η = F * Fᴴ * uE)
    (hproj : ∀ g, pE g * I = I * proj g) (hflip : tE * (I ⊗ₖ I) = (I ⊗ₖ I) * τ)
    (rmul : Fᴴ * mE * (F ⊗ₖ F) = mulC A) (runit : Fᴴ * uE = unitC A)
    (rproj : ∀ g, Fᴴ * pE g * F = flatMat A (A.gradeProj g)) (rflip : (F ⊗ₖ F)ᴴ * tE * (F ⊗ₖ F) = flipC A) :
    CutHostChart A H where
  μ := μ
  η := η
  proj := proj
  τ := τ
  χ := Iᴴ * F
  iso := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc I, hI,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF, Matrix.one_mul, hF]
  read_mul := by
    have hc : I * (Iᴴ * F) = F := by rw [← Matrix.mul_assoc, hI, isometry_range_mul hF]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Fᴴ I, ← hmul,
      Matrix.mul_assoc, Matrix.mul_assoc mE, ← Matrix.mul_kronecker_mul, hc, ← Matrix.mul_assoc, rmul]
  read_unit := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hunit, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hF, Matrix.one_mul, runit]
  read_proj g := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Fᴴ I, ← hproj,
      Matrix.mul_assoc, Matrix.mul_assoc (pE g), ← Matrix.mul_assoc I, hI, isometry_range_mul hF,
      ← Matrix.mul_assoc, rproj]
  read_flip := by
    have hc : (I ⊗ₖ I) * ((Iᴴ * F) ⊗ₖ (Iᴴ * F)) = F ⊗ₖ F := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hI, isometry_range_mul hF]
    have hk : ((Iᴴ * F) ⊗ₖ (Iᴴ * F))ᴴ = (F ⊗ₖ F)ᴴ * (I ⊗ₖ I) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hk, Matrix.mul_assoc (F ⊗ₖ F)ᴴ, ← hflip, Matrix.mul_assoc, Matrix.mul_assoc tE, hc, ← Matrix.mul_assoc,
      rflip]

end SymPlGH.Evaluation.Odd.Codes
