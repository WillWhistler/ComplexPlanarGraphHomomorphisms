module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep

/-!
# Lemma 15.75 · Product and adjoint after the two cuts
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder


variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Multiplication of the compressed chart from multiplication of the uncut chart. -/
theorem chart_comp_mul (E S U V W : Matrix Z Z ℂ) (hE : E * E = E) (hS : S * S = S)
    (hSE : S * E = E * S) (hEU : E * U = U * E) (hSV : S * V = V * S)
    (hUV : U * V = W) :
    E * (S * U * S) * (E * (S * V * S)) = E * (S * W * S) := by
  simpa only [Matrix.mul_assoc] using cut_chart_mul E S U V W hE hS hSE.symm hEU hSV hUV

omit [DecidableEq Z] in
/-- Adjoint of the compressed chart from the adjoint on the uncut chart. -/
theorem chart_comp_star (E S U V : Matrix Z Z ℂ) (hE : Eᴴ = E) (hS : Sᴴ = S)
    (hSE : S * E = E * S) (hEU : E * U = U * E) (hUV : Uᴴ = V) :
    (E * (S * U * S))ᴴ = E * (S * V * S) := by
  have h : E * (S * U * S) = (S * U * S) * E :=
    (show Commute E (S * U * S) from
      Commute.mul_right (Commute.mul_right hSE.symm hEU) hSE.symm).eq
  rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hE, hS, hUV, Matrix.mul_assoc S]

end SymPlGH.Paper.Section15Steps

