module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# Closing the first action of a chart string

Closing the wire makes the two occurrences of the passage adjacent by
cyclicity of trace. The block orthogonality identity then leaves the ordinary
closed chart Gram tensored with the identity of the tail.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {U H Y W : Type} [Fintype U] [DecidableEq U] [Fintype Y] [Fintype W] [DecidableEq W]

private theorem chart_step_trace_blocks {I J : Type} [Fintype I]
    (L : Matrix (I × W) (J × Y) ℂ) (G : Matrix I I ℂ) (j k : J) :
    ptrR (Lᴴ * (G ⊗ₖ (1 : Matrix W W ℂ)) * L) j k =
      ∑ a : W, ((L.submatrix (fun i => (i,a)) (fun y => (j,y)))ᴴ * G *
        (L.submatrix (fun i => (i,a)) (fun y => (k,y)))).trace := by
  rw [← Matrix.trace_sum]
  simp only [ptrR, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype U] [Fintype W] [DecidableEq W] in
private theorem chart_step_column (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (j : U × H) (u a : W) :
    (chartStepAct U B P).submatrix (fun i => (i,a)) (fun y => ((j,u),y)) =
      chartActionColumn (chartSliceArray B) j * passageBlock P a u := by
  obtain ⟨k,h⟩ := j
  ext ⟨i,x⟩ y
  by_cases e : i = k <;>
    simp [chartStepAct, chartActionColumn, chartActBeside_apply, chartSliceArray, Matrix.mul_apply, e]

variable [DecidableEq Y]

/-- With only the first piece inserted, closing the wire leaves the tail untouched. -/
theorem chart_step_bare (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (hp : ∀ u v, (∑ a, passageBlock P a u * (passageBlock P a v)ᴴ) = if u = v then 1 else 0)
    (G : Matrix (U × Y) (U × Y) ℂ) :
    chartStepClose B P (G ⊗ₖ (1 : Matrix W W ℂ)) =
      chartClosedGram (chartSliceArray B) G ⊗ₖ (1 : Matrix W W ℂ) := by
  ext ⟨j,u⟩ ⟨k,v⟩
  rw [chartStepClose, chart_step_trace_blocks, Matrix.kroneckerMap_apply, chartClosedGram_apply]
  simp only [chart_step_column]
  let C := chartActionColumn (U := U) (chartSliceArray B)
  calc
    _ = ((∑ a, passageBlock P a v * (passageBlock P a u)ᴴ) * ((C j)ᴴ * G * C k)).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc _ _ (passageBlock P a v), Matrix.trace_mul_comm]
      simp only [C, Matrix.mul_assoc]
    _ = _ := by
      rw [hp, Matrix.one_apply]
      by_cases h : u = v
      · simp [h, C]
      · simp [h, Ne.symm h]

variable [Fintype H] [DecidableEq H]

/-- An operator passed through the action remains on the right after closing. -/
theorem chart_step_absorb (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (G : Matrix (U × Y) (U × Y) ℂ)
    (J : Matrix ((U × H) × W) ((U × H) × W) ℂ)
    (M : Matrix ((U × Y) × W) ((U × Y) × W) ℂ)
    (hs : M * chartStepAct U B P = (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepAct U B P *
      (J ⊗ₖ (1 : Matrix Y Y ℂ))) :
    chartStepClose B P M = chartStepClose B P (G ⊗ₖ (1 : Matrix W W ℂ)) * J := by
  change ptrR ((chartStepAct U B P)ᴴ * M * chartStepAct U B P) =
    ptrR ((chartStepAct U B P)ᴴ * (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepAct U B P) * J
  rw [← ptrR_mul_kron_one, Matrix.mul_assoc, hs]
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
