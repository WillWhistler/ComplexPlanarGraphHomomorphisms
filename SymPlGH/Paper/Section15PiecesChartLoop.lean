module

public import SymPlGH.Paper.Section15PairsOfLoopsProductRange

/-!
# Closure of the grade-zero factors in the chart product
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T}

/-- The loop product maps the tensor square of the grade-zero range to
the same range. This is the matrix form of closure on pure tensors. -/
theorem chart_loopMul_closed (d : FineCodeData X CR CL) :
    let P := gradeZeroProj d (loopWord true)
    P * (loopMul d true * (P ⊗ₖ P)) = loopMul d true * (P ⊗ₖ P) := by
  dsimp only
  refine loop_matrix_ext_mulVec fun ⟨a,c⟩ => ?_
  simp only [← Matrix.mulVec_mulVec, ← tv_single, loop_kron_mulVec_tv]
  apply gradeZero_mul_closed d true <;>
    rw [Matrix.mulVec_mulVec, (gradeZeroProj_isOrth d (loopWord true)).idempotent]

end SymPlGH.Paper.Section15Steps

