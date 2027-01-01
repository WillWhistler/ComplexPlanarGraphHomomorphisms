module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep

/-!
# Lemma 15.75 · Coordinate regrouping for the uncut recursion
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


set_option maxHeartbeats 700000 in
/-- Regroup the expansion of a passed slice by the leading letter and the tail coordinate.
All dependent word and carrier indices have already been chosen at the call site. -/
theorem chart_uncut_rearrange {I H W X T Z : Type} [Fintype I] [Fintype H] [Fintype W]
    [Fintype X] [Fintype T] [DecidableEq T] [Fintype Z]
    (e : Z ≃ X × T) (v : I × H × W → ℂ)
    (L : I → Matrix X X ℂ) (B : H → Matrix X X ℂ) (C : W → Matrix (X × T) (X × T) ℂ)
    (A : H → W → Matrix X X ℂ) (L' : I → Matrix Z Z ℂ) (B' : H × W → Matrix Z Z ℂ)
    (hL : ∀ i, L' i = (L i ⊗ₖ (1 : Matrix T T ℂ)).submatrix e e)
    (hB : ∀ l w, B' (l,w) = ((B l ⊗ₖ (1 : Matrix T T ℂ)) * C w).submatrix e e)
    (hA : ∀ l w, A l w = ∑ i, v (i,l,w) • (L i * B l)) :
    (∑ i, ∑ h, v (i,h) • (L' i * B' h)) =
      (∑ l, ∑ w, (A l w ⊗ₖ (1 : Matrix T T ℂ)) * C w).submatrix e e := by
  have hterm (i : I) (l : H) (w : W) :
      L' i * B' (l,w) =
        (((L i * B l) ⊗ₖ (1 : Matrix T T ℂ)) * C w).submatrix e e := by
    rw [hL, hB, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  simp only [Fintype.sum_prod_type, hterm, hA, sum_kronecker_place, Matrix.smul_kronecker,
    Matrix.sum_mul, Matrix.smul_mul, submatrix_sum', Matrix.submatrix_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end SymPlGH.Paper.Section15Steps

