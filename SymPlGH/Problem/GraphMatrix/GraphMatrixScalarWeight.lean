module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP

/-!
# Scaling every graph-matrix entry

Each stored edge occurrence contributes one copy of a uniform matrix
scalar. The identity includes loops, repeated edges, isolated vertices
and the empty graph.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- Uniformly scaling a fixed matrix multiplies every graph value by
one scalar per edge occurrence. -/
theorem value_matrix_scalar_mul
    (M : Fin d → Fin d → R) (scalar : R) (code : Code) :
    value (fun i j => scalar * M i j) code =
      scalar ^ code.val.constraints.length * value M code := by
  rw [value_eq_sum, value_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [Finset.prod_mul_distrib]
  simp

end SymPlGH.Problem.GraphMatrix
