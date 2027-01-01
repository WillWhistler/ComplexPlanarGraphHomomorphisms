module

public import SymPlGH.Paper.Section15PiecesChartCoiso
public import SymPlGH.Paper.Section15BundlesLabelsActDagger

/-!
# The adjoint law for a scaled coisometric action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Codes
open scoped Matrix

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A simultaneous real scaling of an algebra product and of its action
cancels out of the adjoint law. -/
theorem chart_dagger_of_scaled_code (K : FrobCode) (B : K.H → Matrix Y Y ℂ)
    (μ : Matrix K.H (K.H × K.H) ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (hm : K.m = s⁻¹ • μ)
    (hb : ∀ h l, B h * B l = ∑ j, μ j (h,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s^2 • (1 : Matrix Y Y ℂ)) (h : K.H) :
    (B h)ᴴ = ∑ j, K.cup h j • B j := by
  let ρ : Matrix Y (K.H × Y) ℂ := Matrix.of fun i p => s⁻¹ * B p.1 i p.2
  have e (j) : placeSlice ρ j = s⁻¹ • B j := rfl
  have hm' (j k) : placeSlice ρ j * placeSlice ρ k = ∑ i, K.m i (j,k) • placeSlice ρ i := by
    simp only [e, hm, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hb,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_comm (μ i (j,k))]
  have hg' : ∑ j, placeSlice ρ j * (placeSlice ρ j)ᴴ = 1 := by
    simp only [e, Matrix.conjTranspose_smul, star_inv₀, hreal, Matrix.smul_mul, Matrix.mul_smul,
      ← Finset.smul_sum, hg, smul_smul]
    rw [sq, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hs hs), one_smul]
  have ha := K.placeSlice_dagger_of_coisometry ρ hm' hg' h
  simp only [e, Matrix.conjTranspose_smul, star_inv₀, hreal] at ha
  have he := congrArg (fun T => s • T) ha
  change s • (s⁻¹ • (B h)ᴴ) = s • ∑ j, K.cup h j • s⁻¹ • B j at he
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul, Finset.smul_sum] at he
  rw [he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm s, smul_smul s, mul_inv_cancel₀ hs, one_smul]

end SymPlGH.Paper.Section15Steps

