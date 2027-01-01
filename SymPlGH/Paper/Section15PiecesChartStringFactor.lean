module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Factoring one block through a passed word

A left inverse for the passage blocks recovers a chosen coordinate of the
word. This expresses a block with an arbitrary first operator as a sum
of first operators followed by the passed word.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {Λ Y T W : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

/-- A pair of operators conjugated by the numbering passage. -/
def chartRightFactor (c : Matrix (Y × Λ) (Λ × Y) ℂ) (A : Matrix Y Y ℂ) (L : Matrix Λ Λ ℂ) :
    Matrix (Λ × Y) (Λ × Y) ℂ :=
  cᴴ * (A ⊗ₖ L) * c

/-- A first operator and an operator on the numbered tail, conjugated by
the numbering passage through the first strand. -/
def chartStringBlock (c : Matrix (Y × Λ) (Λ × Y) ℂ) (A : Matrix Y Y ℂ) (X : Matrix (Λ × T) (Λ × T) ℂ) :
    Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (A ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (c ⊗ₖ (1 : Matrix T T ℂ))

/-- Multiplying by a first factor acts independently on the first
operator and on the numbering of the tail. -/
theorem chart_string_block_mul (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (A : Matrix Y Y ℂ) (L : Matrix Λ Λ ℂ) (B : Matrix Y Y ℂ) (X : Matrix (Λ × T) (Λ × T) ℂ) :
    (chartRightFactor c A L ⊗ₖ (1 : Matrix T T ℂ)) * chartStringBlock c B X =
      chartStringBlock c (A * B) ((L ⊗ₖ (1 : Matrix T T ℂ)) * X) := by
  have hf : (chartRightFactor c A L ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) =
      (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((A ⊗ₖ L) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [chartRightFactor, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc (cᴴ * _), hc, Matrix.mul_one (cᴴ * _)]
  rw [chartStringBlock, chartStringBlock, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hf,
    Matrix.mul_assoc (cᴴ ⊗ₖ _), ← kron_assoc_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

omit [DecidableEq Λ] [DecidableEq Y] [DecidableEq W] in
private theorem chart_string_block_sum (c : Matrix (Y × Λ) (Λ × Y) ℂ)
    (B : W → Matrix Y Y ℂ) (X : Matrix (Λ × T) (Λ × T) ℂ) :
    chartStringBlock c (∑ w, B w) X = ∑ w, chartStringBlock c (B w) X := by
  simp only [chartStringBlock, sum_kronecker', submatrix_sum', Matrix.mul_sum, Matrix.sum_mul]

/-- A left inverse to the passage blocks recovers the chosen tail coordinate
as a sum of products with the passed tail. -/
theorem chart_string_factor (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (P : Matrix (Y × W) (W × Y) ℂ) (K : W → Matrix (Λ × T) (Λ × T) ℂ)
    (U : W → W → Matrix Y Y ℂ)
    (hu : ∀ k j, (∑ w, U k w * passageBlock P j w) = if k = j then 1 else 0)
    (A : Matrix Y Y ℂ) (L : Matrix Λ Λ ℂ) (k : W) :
    chartStringBlock c A ((L ⊗ₖ (1 : Matrix T T ℂ)) * K k) =
      ∑ w, (chartRightFactor c (A * U k w) L ⊗ₖ (1 : Matrix T T ℂ)) * afterP c P w K := by
  have hpass (w : W) : afterP c P w K = ∑ j, chartStringBlock c (passageBlock P j w) (K j) := by
    simp only [afterP, chartStringBlock, submatrix_sum', Matrix.mul_sum, Matrix.sum_mul]
  have hsum (j : W) :
      (∑ w, chartStringBlock c (A * U k w * passageBlock P j w) ((L ⊗ₖ (1 : Matrix T T ℂ)) * K j)) =
      if k = j then chartStringBlock c A ((L ⊗ₖ (1 : Matrix T T ℂ)) * K j) else 0 := by
    rw [← chart_string_block_sum]
    simp only [Matrix.mul_assoc, ← Matrix.mul_sum, hu]
    split <;> simp [chartStringBlock]
  simp only [hpass, Matrix.mul_sum, chart_string_block_mul c hc]
  rw [Finset.sum_comm]
  simp only [hsum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end SymPlGH.Paper.Section15Steps
