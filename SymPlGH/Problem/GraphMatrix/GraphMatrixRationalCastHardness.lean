module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentHardnessTransfer
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentationDomain
public import SymPlGH.Statement.RationalScalarRetractionProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Rational graph matrices in a fixed exact field

The graph sum of a fixed rational matrix lies in the rational subfield
of every presented coefficient field. The presentation's costed
rational retraction reads that exact answer. This transfers a rational
hard source without a denominator-clearing argument for each matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d h : ℕ}

/-- Graph evaluation commutes with the rational algebra map, including
empty graphs, loops, and repeated edge occurrences. -/
theorem value_rational_cast
    (P : Presentation d) (M : Fin h → Fin h → ℚ)
    (code : Code) :
    value (fun i j => (M i j : P.K)) code =
      (algebraMap ℚ P.K) (value M code) := by
  classical
  simp only [value_eq_sum, map_sum, map_prod]
  apply Finset.sum_congr rfl
  intro assignment _
  apply Finset.prod_congr rfl
  intro edge _
  exact (map_ratCast (algebraMap ℚ P.K) _).symm

end SymPlGH.Problem.GraphMatrix
