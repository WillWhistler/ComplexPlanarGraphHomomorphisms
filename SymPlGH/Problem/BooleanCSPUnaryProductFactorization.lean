module

public import SymPlGH.Problem.CSP
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Semantic factorization of unary tensor-product Boolean CSPs

When every constraint weight is a scalar times a product of unary
port factors, the full partition function is one scalar product times
one independent two-point sum per variable. This is the semantic
identity behind the source-paid product packet compiler.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators

variable {K : Type*} [CommSemiring K]
    (problem : WeightedInstance K 2)

/-- Local scalar and unary port factors for every constraint
occurrence. Repeated variables in a scope are allowed. -/
structure UnaryProductFactorization where
  scalar : problem.Constraint → K
  factor : (constraint : problem.Constraint) →
    Fin (problem.arity constraint) → Fin 2 → K
  signature_eq : ∀ (constraint : problem.Constraint)
      (assignment : Fin (problem.arity constraint) → Fin 2),
    problem.signature constraint assignment =
      scalar constraint *
        ∏ port, factor constraint port (assignment port)

/-- The total unary weight accumulated at one source variable and
one Boolean colour. Every occurrence contributes once, including
repeated occurrences in the same constraint. -/
def UnaryProductFactorization.variableWeight
    (data : UnaryProductFactorization problem)
    (vertex : problem.Variable) (colour : Fin 2) : K :=
  ∏ constraint : problem.Constraint,
    ∏ port : Fin (problem.arity constraint),
      if problem.variableAt constraint port = vertex then
        data.factor constraint port colour else 1

private theorem unaryFactor_prod_reindex
    (data : UnaryProductFactorization problem)
    (assignment : problem.Variable → Fin 2) :
    (∏ constraint : problem.Constraint,
      ∏ port : Fin (problem.arity constraint),
        data.factor constraint port
          (assignment (problem.variableAt constraint port))) =
      ∏ vertex : problem.Variable,
        data.variableWeight problem vertex (assignment vertex) := by
  classical
  unfold UnaryProductFactorization.variableWeight
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro constraint _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro port _
  simp

/-- Under a local unary product factorization, one assignment weight
separates into the product of all local scalars and the product of
the corresponding variable weights. -/
theorem UnaryProductFactorization.assignmentWeight_eq
    (data : UnaryProductFactorization problem)
    (assignment : problem.Variable → Fin 2) :
    problem.assignmentWeight assignment =
      (∏ constraint : problem.Constraint, data.scalar constraint) *
      (∏ vertex : problem.Variable,
        data.variableWeight problem vertex (assignment vertex)) := by
  classical
  unfold WeightedInstance.assignmentWeight
  simp_rw [data.signature_eq]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact unaryFactor_prod_reindex problem data assignment

/-- Full Boolean CSP partition value for unary tensor-product
constraints. This finite identity is independent of planarity. -/
theorem UnaryProductFactorization.partitionFunction_eq
    (data : UnaryProductFactorization problem) :
    problem.partitionFunction =
      (∏ constraint : problem.Constraint, data.scalar constraint) *
      (∏ vertex : problem.Variable,
        (data.variableWeight problem vertex 0 +
          data.variableWeight problem vertex 1)) := by
  classical
  unfold WeightedInstance.partitionFunction
  simp_rw [data.assignmentWeight_eq problem]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum]
  simp [Fin.sum_univ_two]

end SymPlGH.Problem.CSP
