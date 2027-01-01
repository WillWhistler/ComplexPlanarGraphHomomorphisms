module
public import SymPlGH.Paper.Section15PiecesChartSummandDirectCross

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice sum_kronecker_place kronecker_sum_place)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace ChartDirect
variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (Z : Matrix (stringWire d (loopWord true)) I ℂ)
  (A : Matrix (stringWire d (loopWord true)) J ℂ)
  (hZ : Zᴴ * Z = 1) (hZ' : Z * Zᴴ = centreProj d true)
  (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = gradeZeroProj d (loopWord true))
  (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)

omit [DecidableEq J] in
private theorem loopRead_comp {B : Type} (R : Matrix J B ℂ) (x : B) :
    chartLoopRead d (A * R) x = ∑ y, R y x • chartLoopRead d A y := by
  simp only [chartLoopRead, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by rw [mul_comm]

omit [DecidableEq J] [DecidableEq I] [Fintype J] [Fintype I] in
include F G in
theorem loopRead_product (i : I) (x : J) :
    chartLoopRead d Z i * chartLoopRead d A x =
      chartLoopRead d (loopMul d true * (Z ⊗ₖ A)) (i,x) := by
  simp only [chartLoopRead]
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, loopHat_mul d F G, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm (loopMul d true _ _), mul_assoc, mul_left_comm]

include F G hZ hZ' hA hA' in
theorem loopRead_exchange (i : I) (x : J) :
    chartLoopRead d Z i * chartLoopRead d A x =
      ∑ j, ∑ y, ((Aᴴ ⊗ₖ Zᴴ) * loopCross d true * (Z ⊗ₖ A)) (y,j) (i,x) •
         (chartLoopRead d A y * chartLoopRead d Z j) := by
  rw [loopRead_product d Z A F G, mul_cross d Z A hZ hZ' hA hA', loopRead_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [loopRead_product d A Z F G]

omit [DecidableEq I] [Fintype I] in
include hA hA' in
private theorem normalized_inclusion (σ r : ℂ) (hσ : σ ≠ 0) (h : A * (Aᴴ * Z) = Z) :
    A * ((σ • centreMul₀ d true A) *
      (((σ * r)⁻¹ • (Aᴴ * Z)) ⊗ₖ (1 : Matrix J J ℂ))) =
        r⁻¹ • (loopMul d true * (Z ⊗ₖ A)) := by
  rw [← Matrix.mul_assoc, Matrix.mul_smul, ← zeroAlgMul₀_intertwine hA hA',
    Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_smul, h, Matrix.smul_kronecker, Matrix.mul_smul, smul_smul, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]

omit [DecidableEq I] [Fintype I] in
include F G hA hA' in
theorem loopRead_normalized (σ r : ℂ) (hσ : σ ≠ 0) (h : A * (Aᴴ * Z) = Z) (i : I) (x : J) :
    ∑ y, ((σ • centreMul₀ d true A) *
      (((σ * r)⁻¹ • (Aᴴ * Z)) ⊗ₖ (1 : Matrix J J ℂ))) y (i,x) • chartLoopRead d A y =
        r⁻¹ • (chartLoopRead d Z i * chartLoopRead d A x) := by
  rw [← loopRead_comp, normalized_inclusion d Z A hA hA' σ r hσ h, loopRead_product d Z A F G]
  simp only [chartLoopRead, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

end ChartDirect

end SymPlGH.Paper.Section15Steps
