module

public import SymPlGH.Paper.Section15PiecesChartDagger
public import SymPlGH.Paper.Section15PiecesChartSpecial

/-!
# The unscaled expression for the chart adjoint
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

open SymPlGH.Evaluation.Odd.Codes
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
/-- For a normalized special product with reciprocally normalized unit, the
adjoint coefficients can be read off the original product and unit. -/
theorem chart_dagger_of_special {H Y : Type} [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] (B : H → Matrix Y Y ℂ)
    (μ : Matrix H (H × H) ℂ) (u : Matrix H Unit ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (hf : SpecialDaggerFrobeniusMatrix (s⁻¹ • μ) (s • u) 1)
    (hb : ∀ h l, B h * B l = ∑ j, μ j (h,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s^2 • (1 : Matrix Y Y ℂ)) (h : H) :
    (B h)ᴴ = ∑ j, (μᴴ * u) (h,j) () • B j := by
  let K : FrobCode := {
    H := H
    P := 1
    m := s⁻¹ • μ
    η := s • u
    idem := Matrix.mul_one _
    adj := Matrix.conjTranspose_one
    supp := ⟨Matrix.one_mul _, by rw [Matrix.one_kronecker_one, Matrix.mul_one],
      by rw [Matrix.one_kronecker_one, Matrix.mul_one], Matrix.one_mul _, hf.leftUnit, hf.rightUnit, hf.assoc⟩
    frob := hf }
  have hh := chart_dagger_of_scaled_code K B μ s hs hreal rfl hb hg h
  change (B h)ᴴ = ∑ j, ((s⁻¹ • μ)ᴴ * (s • u)) (h,j) () • B j at hh
  rw [Matrix.conjTranspose_smul, star_inv₀, hreal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at hh
  exact hh
end SymPlGH.Paper.Section15Steps

