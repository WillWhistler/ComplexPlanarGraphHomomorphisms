module

public import SymPlGH.Paper.Section15PiecesChartLinearity

/-!
# The left action on the balanced chart

Split the input along the slice coordinates. Left multiplication acts on the
numbering vector of each summand and therefore passes through the chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

/-- The chart intertwines the left regular actions on the lift and on the wire. -/
theorem liftChart_left (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (B : H → Matrix Y Y ℂ) (z : Λ → ℂ) (a : Λ × H → ℂ) :
    liftChart A P B ((leftMulR A z ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) =
      (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * liftChart A P B a := by
  have ha : a = ∑ j : H, chartPure (fun i => a (i, j)) (Pi.single j 1) := by
    funext ⟨i, t⟩
    simp [chartPure, Pi.single_apply]
  have hp (x : Λ → ℂ) (b : H → ℂ) :
      (leftMulR A z ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ chartPure x b =
        chartPure (regAlgProd A z x) b := by
    rw [regAlgProd_eq_leftMulR]
    funext ⟨i, t⟩
    simp [Matrix.mulVec, dotProduct, chartPure, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
  rw [ha, Matrix.mulVec_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp, liftChart_pure A hA hmu P hL hU, liftChart_pure A hA hmu P hL hU,
    leftMulR_regAlgProd A hA, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
