module

public import SymPlGH.Paper.Section15PiecesChartStringFactor

/-!
# Products and sums of blocks on numbered strings

The numbering passage cancels between consecutive blocks. Placing operators
before and after a tail operator therefore gives the corresponding product
with the whole block.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {Λ Y T : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]

/-- Two blocks multiply separately on the first strand and the numbered tail. -/
theorem chart_string_block_prod (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (A B : Matrix Y Y ℂ) (S X : Matrix (Λ × T) (Λ × T) ℂ) :
    chartStringBlock c A S * chartStringBlock c B X = chartStringBlock c (A * B) (S * X) := by
  let u := c ⊗ₖ (1 : Matrix T T ℂ)
  let v := cᴴ ⊗ₖ (1 : Matrix T T ℂ)
  let F := fun (A : Matrix Y Y ℂ) (S : Matrix (Λ × T) (Λ × T) ℂ) =>
    (A ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  have hu : u * v = 1 := by
    rw [show u = c ⊗ₖ (1 : Matrix T T ℂ) from rfl, show v = cᴴ ⊗ₖ (1 : Matrix T T ℂ) from rfl,
      ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hm : F A S * F B X = F (A * B) (S * X) := by
    unfold F
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  change v * F A S * u * (v * F B X * u) = v * F (A * B) (S * X) * u
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (v * F A S), hu,
    Matrix.mul_one, Matrix.mul_assoc v, hm]

/-- Placing two matrices around the tail is the same as multiplying the
block on each side by the corresponding placed operator. -/
theorem chart_string_block_sandwich (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (A : Matrix Y Y ℂ) (S X T' : Matrix (Λ × T) (Λ × T) ℂ) :
    chartStringBlock c A (S * X * T') = afterD c S * chartStringBlock c A X * afterD c T' := by
  change _ = chartStringBlock c 1 S * chartStringBlock c A X * chartStringBlock c 1 T'
  rw [chart_string_block_prod c hc, chart_string_block_prod c hc, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq Λ] [DecidableEq Y] in
/-- Scalar multiplication in the tail commutes with placement. -/
theorem chart_string_block_smul (c : Matrix (Y × Λ) (Λ × Y) ℂ) (A : Matrix Y Y ℂ)
    (r : ℂ) (X : Matrix (Λ × T) (Λ × T) ℂ) :
    chartStringBlock c A (r • X) = r • chartStringBlock c A X := by
  rw [chartStringBlock, chartStringBlock, Matrix.kronecker_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rfl

omit [DecidableEq Λ] [DecidableEq Y] in
/-- A sum on the tail places as the sum of its blocks. -/
theorem chart_string_block_sum (c : Matrix (Y × Λ) (Λ × Y) ℂ) (A : Matrix Y Y ℂ)
    {ι : Type} [Fintype ι] (K : ι → Matrix (Λ × T) (Λ × T) ℂ) :
    chartStringBlock c A (∑ i, K i) = ∑ i, chartStringBlock c A (K i) := by
  simp only [chartStringBlock, SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place,
    submatrix_sum', Matrix.mul_sum, Matrix.sum_mul]

end SymPlGH.Paper.Section15Steps
