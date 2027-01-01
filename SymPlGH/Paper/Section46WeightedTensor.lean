module

public import SymPlGH.Paper.Section46WeightedSpin

/-!
# Independent row transitions on the colouring side
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

omit [DecidableEq X] in
theorem rowTensor_mul (A B : Fin k → Matrix X X ℂ) :
    rowTensor A * rowTensor B = rowTensor (fun i => A i * B i) := by
  ext x y
  simp only [rowTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => X)
    (fun i a => A i (x i) a * B i a (y i))).symm

omit [DecidableEq X] in
theorem rowTensor_trace (A : Fin k → Matrix X X ℂ) :
    (rowTensor A).trace = ∏ i, (A i).trace := by
  simp only [rowTensor, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => X) (fun i a => A i a a)).symm

omit [Fintype X] in
theorem rowTensor_one : rowTensor (fun _ : Fin k => (1 : Matrix X X ℂ)) = 1 := by
  ext x y
  simp only [rowTensor, Matrix.of_apply, Matrix.one_apply, Fintype.prod_ite_zero,
    Finset.prod_const_one, funext_iff]

end SymPlGH.Paper.MatchgateCycles.Weighted

