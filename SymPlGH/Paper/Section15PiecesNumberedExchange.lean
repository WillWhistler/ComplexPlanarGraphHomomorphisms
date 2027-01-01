module

public import SymPlGH.Paper.Section15PiecesBalancedChart

/-!
# Exchanging a right-linear slice with a numbering

Both sides of the exchange are right-linear. On the unit columns the left
side reads a single numbered input, while the right side is the prescribed
linear combination of the unnumbered slices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype H]

private theorem exchange_unitCol_entry (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (T : Matrix (Λ × Y) (Λ × Y) ℂ) (n : Λ) (p : Λ × Y) (v : Y) :
    (T * (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * unitCols (Y := Y) A) p v =
      T p (n,v) := by
  have hcol (b : Λ) (y : Y) :
      ((leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * unitCols (Y := Y) A) (b,y) v =
        if y = v then (Pi.single n 1 : Λ → ℂ) b else 0 := by
    rw [kron_one_mul_apply'']
    by_cases hy : y = v
    · simp only [unitCols, Matrix.of_apply, ite_eq_left hy]
      exact congrFun (StepsBimoduleMaps.leftMulR_mulVec_unit A hmu (Pi.single n 1)) b
    · simp [unitCols, hy]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [hcol, Pi.single_apply]

/-- The entries of a right-linear family determine its mixed products with
the left action of basis numberings. -/
theorem numbered_exchange_of_entries (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hPL : P.PassLeft A) (hP : P.PassUnit A)
    (D : H → Matrix (Λ × Y) (Λ × Y) ℂ) (hD : ∀ j, RightLin A P P (D j))
    (B : H → Matrix Y Y ℂ) (W : Matrix (Λ × H) (H × Λ) ℂ)
    (hw : ∀ h i n u v, D h (i,u) (n,v) = ∑ j, W (i,j) (h,n) * B j u v)
    (hu : ∀ j, D j * unitCols (Y := Y) A =
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ B j) * unitCols (Y := Y) A)
    (h : H) (n : Λ) :
    D h * (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ i, ∑ j, W (i,j) (h,n) •
        ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * D j) := by
  have hL (i : Λ) :
      RightLin A P P (leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) :=
    leftMul_comm_rightAct A hA P hPL (Pi.single i 1)
  apply rightLin_eq_of_unitCols A A.unit_mul P P hP ((hD h).mul (hL n))
  · intro z
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [((hL i).mul (hD j)) z]
  · let a : Λ × H → ℂ := fun p => W p (h,n)
    calc
      _ = chartSliceSum A B a * unitCols (Y := Y) A := by
        ext ⟨i,u⟩ v
        rw [exchange_unitCol_entry A hmu, chartSliceSum_unitCols A hmu]
        exact hw h i n u v
      _ = _ := by
        change (∑ i, ∑ j, a (i,j) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((1 : Matrix Λ Λ ℂ) ⊗ₖ B j))) * unitCols (Y := Y) A = _
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc, hu, a]

end SymPlGH.Paper.Section15Steps

