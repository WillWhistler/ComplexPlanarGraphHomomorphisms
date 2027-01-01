module
public import SymPlGH.Paper.Section15PiecesChartSummandDirect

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

variable {V H K X I : Type} [Fintype V] [Fintype H] [Fintype K] [Fintype X] [Fintype I] [DecidableEq V]
  (A : X → Matrix V V ℂ) (Z : I → Matrix V V ℂ)
  (S : H → X → Matrix V V ℂ) (T : K → I → Matrix V V ℂ)
  (D : Matrix (X × I) (I × X) ℂ) (C : Matrix (H × K) (K × H) ℂ)
  (m : Matrix X (I × X) ℂ) (ρ : K → Matrix H H ℂ) (r : ℂ)
  (hT : ∀ h i x, T h i * (A x)ᵀ = ∑ j, ∑ y, D (y,i) (j,x) • ((A y)ᵀ * T h j))
  (hAZ : ∀ i x, Z i * A x = ∑ j, ∑ y, D (y,j) (i,x) • (A y * Z j))
  (hS : ∀ h l x i, ∑ k, ∑ b, C (b,k) (h,l) • (S b x * T k i) =
      ∑ z, ∑ w, D (x,i) (z,w) • (T h z * S l w))
  (hM : ∀ h l y, ∑ b, ρ h b l • S b y = ∑ i, ∑ x, m y (i,x) • (T h i * S l x))
  (hZ : ∀ i x, ∑ y, m y (i,x) • A y = r • (Z i * A x))

def firstLeg (l : H) := (∑ x, (A x)ᵀ * S l x) ⊗ₖ (1 : Matrix V V ℂ)
def secondLeg (l : H) := ∑ x, S l x ⊗ₖ A x

private theorem transpose3 {I J K Y : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommMonoid Y]
    (f : I → J → K → Y) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [Fintype K] [DecidableEq V] in
include hM hZ in
theorem second_product (h : K) (l : H) :
    ∑ b, ρ h b l • secondLeg A S b = (r • secondLeg Z T h) * secondLeg A S l := by
  unfold secondLeg
  conv_lhs => simp only [Finset.smul_sum, ← Matrix.smul_kronecker]
  rw [Finset.sum_comm]
  simp only [← sum_kronecker_place, hM]
  conv_lhs => simp only [sum_kronecker_place, Matrix.smul_kronecker]
  rw [← transpose3 (fun i x y => m y (i,x) • ((T h i * S l x) ⊗ₖ A y))]
  conv_lhs => simp only [← Matrix.kronecker_smul, ← kronecker_sum_place, hZ]
  simp only [Matrix.kronecker_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Finset.smul_sum]
  exact Finset.sum_comm

omit [Fintype K] [DecidableEq V] in
include hM hZ in
private theorem first_raw (h : K) (l : H) :
    ∑ b, ρ h b l • (∑ y, (A y)ᵀ * S b y) =
    ∑ i, ∑ x, (r • (Z i * A x))ᵀ * (T h i * S l x) := by
  simp only [Finset.smul_sum, ← Matrix.mul_smul]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, hM]
  conv_lhs => simp only [Matrix.mul_sum, Matrix.mul_smul]
  rw [← transpose3 (fun i x y => m y (i,x) • ((A y)ᵀ * (T h i * S l x)))]
  simp only [← Matrix.smul_mul, ← Matrix.transpose_smul, ← Matrix.sum_mul, ← Matrix.transpose_sum, hZ]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

omit [Fintype K] in
include hM hZ hT hAZ in
theorem first_product (h : K) (l : H) :
    ∑ b, ρ h b l • firstLeg A S b = (r • firstLeg Z T h) * firstLeg A S l := by
  unfold firstLeg
  rw [← Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [← Matrix.smul_kronecker, ← sum_kronecker_place]
  congr 1
  rw [first_raw A Z S T m ρ r hM hZ]
  conv_lhs => simp only [hAZ, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_mul,
     Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum]
  conv_rhs => simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum,
    Matrix.mul_assoc]
  conv_rhs => simp only [← Matrix.mul_assoc (T h _) (A _)ᵀ, hT, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mul_assoc]

include hS hT in
theorem mixed_product (h : K) (l : H) :
    (r • secondLeg Z T h) * firstLeg A S l =
      ∑ k, ∑ b, C (b,k) (h,l) • (firstLeg A S b * (r • secondLeg Z T k)) := by
  unfold firstLeg secondLeg
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_comm _ r, ← Finset.smul_sum]
  apply congrArg (fun B : Matrix (V × V) (V × V) ℂ => r • B)
  simp only [sum_kronecker_place, Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => simp only [← Matrix.mul_assoc, hT, Matrix.sum_mul, Matrix.smul_mul, sum_kronecker_place,
    Matrix.smul_kronecker]
  rw [← Fintype.sum_prod_type' (fun k b => ∑ i, ∑ x, C (b,k) (h,l) •
      (((A x)ᵀ * S b x * T k i) ⊗ₖ Z i))]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [transpose3 (fun x j y => D (y,i) (j,x) • (((A y)ᵀ * T h j * S l x) ⊗ₖ Z i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Matrix.mul_assoc, ← Matrix.smul_kronecker, ← sum_kronecker_place,
    ← Matrix.mul_smul (A y)ᵀ, ← Matrix.mul_sum _ _ (A y)ᵀ, hS]

end ChartDirect

end SymPlGH.Paper.Section15Steps
