module

public import SymPlGH.Paper.Section15PiecesChartAssoc
public import SymPlGH.Paper.Section15PiecesChartUnitLaws
public import SymPlGH.Paper.Section15PiecesChartMulGram
public import SymPlGH.Paper.Section15PiecesChartFrob

/-!
# The special dagger Frobenius algebra for the chart
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The two grade-zero factors, with product divided by the loop scale
and unit multiplied by that scale, form a special dagger Frobenius algebra. -/
theorem chart_pairs_laws {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (stringWire d (pairWord true)) K ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    SpecialDaggerFrobeniusMatrix ((loopScale d true : ℂ)⁻¹ • pairsMul₀ d true ι)
      ((loopScale d true : ℂ) • pairsUnit₀ d true ι) 1 := by
  set s : ℂ := (loopScale d true : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (loopProj_spec d true).1.ne'
  have hss : s⁻¹ * star s⁻¹ * s^2 = 1 := by
    rw [star_inv₀, show star s = s by rw [hs, Complex.star_def, Complex.conj_ofReal],
      ← mul_inv, sq, inv_mul_cancel₀ (mul_ne_zero hs0 hs0)]
  refine specialDaggerFrobenius_of_assoc_unit_special _ _ ?_ ?_ ?_ ?_
  · rw [insertLeftUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      chart_pairsMul₀_left_unit d hι hp]
  · rw [insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      chart_pairsMul₀_right_unit d hι hp]
  · rw [multiplyFirstPair_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, chart_pairsMul₀_assoc d hι hp]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, chart_pairsMul₀_gram d hι hp,
      smul_smul, smul_smul, hss, one_smul]
end SymPlGH.Paper.Section15Steps

