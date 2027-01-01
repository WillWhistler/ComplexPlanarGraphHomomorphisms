module

public import SymPlGH.Paper.Section15PiecesChartExpansion

/-!
# The balanced action on pure tensors

A pure tensor acts by the passed slice of its second factor followed by
left multiplication by its first factor. This determines the action on the
unit and on all coordinate vectors of the lift.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype H]

/-- The balanced action of a numbered lift before cutting to a piece. -/
def liftChart (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ) (B : H → Matrix Y Y ℂ) :
    (Λ × H → ℂ) →ₗ[ℂ] Matrix (Λ × Y) (Λ × Y) ℂ :=
  (balancedCore A P).comp (chartSliceSum A B)

/-- A pure tensor of a numbering vector and a slice vector. -/
def chartPure (x : Λ → ℂ) (b : H → ℂ) : Λ × H → ℂ := fun p => x p.1 * b p.2

variable (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
  (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
  (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A) (B : H → Matrix Y Y ℂ)

include hA hmu hL hU

theorem liftChart_pure (x : Λ → ℂ) (b : H → ℂ) :
    liftChart A P B (chartPure x b) =
      (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (∑ j, b j • B j) := by
  have hx : (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ i, x i • (leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    ext ⟨u, y⟩ ⟨v, z⟩
    simp [Matrix.kroneckerMap_apply, leftMulR, Pi.single_apply, Matrix.sum_apply,
      Finset.sum_mul, mul_assoc, mul_left_comm]
  rw [liftChart, LinearMap.comp_apply, balancedCore_chartSliceSum A hA hmu P hL hU, hx]
  rw [Finset.sum_mul]
  simp only [chartPure, map_sum, map_smul, Matrix.smul_mul]
  simp only [Finset.mul_sum, Matrix.mul_smul, Finset.smul_sum, mul_smul]

theorem liftChart_unit (u : H → ℂ) (h : ∑ j, u j • B j = 1) :
    liftChart A P B (chartPure A.unit u) = 1 := by
  rw [liftChart_pure A hA hmu P hL hU, h, passedSlice_one, leftMulR_unit',
    Matrix.one_kronecker_one, Matrix.mul_one]

theorem liftChart_single [DecidableEq H] (i : Λ) (j : H) :
    liftChart A P B (Pi.single (i, j) 1) =
      (leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B j) := by
  have hs : (Pi.single (i, j) 1 : Λ × H → ℂ) = chartPure (Pi.single i 1) (Pi.single j 1) := by
    funext ⟨a, b⟩
    by_cases ha : a = i <;> simp [ha, Pi.single_apply, chartPure]
  rw [hs, liftChart_pure A hA hmu P hL hU]
  simp [Pi.single_apply, ite_smul]

end SymPlGH.Paper.Section15Steps
