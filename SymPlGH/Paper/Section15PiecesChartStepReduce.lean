module

public import SymPlGH.Paper.Section15PiecesChartStepGramEntry
public import SymPlGH.Paper.Section15PiecesChartGramNaturality

/-!
# Closing the tail of the chart Gram

Maps on the preceding factors pass through the closure on either side.
The remaining identity factor is preserved block by block.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {U Y W X : Type} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

private theorem chart_step_lr (B : Matrix X (W × X) ℂ)
    (A : Matrix Y U ℂ) (D : Matrix U Y ℂ) (T : Matrix (U × X) (U × X) ℂ) :
    chartClosedGram B ((A ⊗ₖ (1 : Matrix X X ℂ)) * T * (D ⊗ₖ (1 : Matrix X X ℂ))) =
      (A ⊗ₖ (1 : Matrix W W ℂ)) * chartClosedGram B T * (D ⊗ₖ (1 : Matrix W W ℂ)) := by
  have ha := congrArg Matrix.conjTranspose (chartActBeside_intertwine B Aᴴ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at ha
  change ptrR ((chartActBeside Y B)ᴴ * ((A ⊗ₖ (1 : Matrix X X ℂ)) * T *
      (D ⊗ₖ (1 : Matrix X X ℂ))) * chartActBeside Y B) =
    _ * ptrR ((chartActBeside U B)ᴴ * T * chartActBeside U B) * _
  rw [← ptrR_kron_one_mul, ← ptrR_mul_kron_one]
  simp only [Matrix.mul_assoc]
  rw [chartActBeside_intertwine B D, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

omit [Fintype W] [DecidableEq W] [DecidableEq X] in
private theorem chart_step_id (C : W → Matrix X X ℂ) (T : Matrix (U × X) (U × X) ℂ) :
    chartClosedGram (chartSliceArray C) (((1 : Matrix Y Y ℂ) ⊗ₖ T).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ chartClosedGram (chartSliceArray C) T).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨y,i⟩,a⟩ ⟨⟨z,j⟩,b⟩
  have hb : chartStepBlock (((1 : Matrix Y Y ℂ) ⊗ₖ T).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) (y,i) (z,j) =
      if y = z then chartStepBlock T i j else 0 := by
    ext x x'
    by_cases h : y = z <;> simp [chartStepBlock, h]
  rw [chart_step_gram_entry, hb]
  change _ = (1 : Matrix Y Y ℂ) y z * chartClosedGram (chartSliceArray C) T (i,a) (j,b)
  rw [chart_step_gram_entry, Matrix.one_apply]
  split <;> simp

/-- Closing the final wire commutes with placing the tail operator behind the first wire. -/
theorem chart_step_reduce (C : W → Matrix X X ℂ) (c : Matrix (Y × U) (U × Y) ℂ)
    (G : Matrix (U × Y) (U × Y) ℂ) (T : Matrix (U × X) (U × X) ℂ) :
    chartClosedGram (chartSliceArray C) ((G ⊗ₖ (1 : Matrix X X ℂ)) * chartStepAfter c T) =
      (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepAfter c (chartClosedGram (chartSliceArray C) T) := by
  simp only [chartStepAfter, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [chart_step_lr, chart_step_id]

end SymPlGH.Paper.Section15Steps
