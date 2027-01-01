module

public import SymPlGH.Problem.CSP
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Product-type Boolean CSP semantics

Cai–Fu product-type signatures are products of unary factors and
binary equality or disequality factors. This module records the latter
as an explicit finite list of ordered port pairs. It separates the
local product representation from the global parity constraints, with
no assumption that the constraint scopes have distinct variables.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators Classical

/-- One equality or disequality factor between two ordered ports.
Equal port numbers are allowed, so a self-disequality is inconsistent. -/
structure BooleanPortParity (arity : ℕ) where
  left : Fin arity
  right : Fin arity
  unequal : Bool

/-- Satisfaction of one binary product-type factor. -/
def BooleanPortParity.Holds {arity : ℕ} (relation : BooleanPortParity arity)
    (assignment : Fin arity → Fin 2) : Prop :=
  if relation.unequal then
    assignment relation.left ≠ assignment relation.right
  else
    assignment relation.left = assignment relation.right

variable {K : Type*} [CommSemiring K]
    (problem : WeightedInstance K 2)

/-- A concrete product-type representation for every local tensor.
The relation list may have repeated factors and may mention the same
port twice; both are valid in the published product-type definition. -/
structure ProductTypeFactorization where
  scalar : problem.Constraint → K
  unary : (constraint : problem.Constraint) →
    Fin (problem.arity constraint) → Fin 2 → K
  relations : (constraint : problem.Constraint) →
    List (BooleanPortParity (problem.arity constraint))
  signature_eq : ∀ (constraint : problem.Constraint)
      (assignment : Fin (problem.arity constraint) → Fin 2),
    problem.signature constraint assignment =
      scalar constraint *
        (∏ port, unary constraint port (assignment port)) *
        (if ∀ relation ∈ relations constraint,
            relation.Holds assignment then 1 else 0)

/-- Product of unary factors incident with one source variable. -/
def ProductTypeFactorization.variableWeight
    (data : ProductTypeFactorization problem)
    (vertex : problem.Variable) (colour : Fin 2) : K :=
  ∏ constraint : problem.Constraint,
    ∏ port : Fin (problem.arity constraint),
      if problem.variableAt constraint port = vertex then
        data.unary constraint port colour else 1

/-- The global parity system obtained from all binary port factors. -/
def ProductTypeFactorization.Consistent
    (data : ProductTypeFactorization problem)
    (assignment : problem.Variable → Fin 2) : Prop :=
  ∀ constraint : problem.Constraint,
    ∀ relation ∈ data.relations constraint,
      relation.Holds (problem.localAssignment assignment constraint)

private theorem productType_unary_reindex
    (data : ProductTypeFactorization problem)
    (assignment : problem.Variable → Fin 2) :
    (∏ constraint : problem.Constraint,
      ∏ port : Fin (problem.arity constraint),
        data.unary constraint port
          (assignment (problem.variableAt constraint port))) =
      ∏ vertex : problem.Variable,
        data.variableWeight problem vertex (assignment vertex) := by
  classical
  unfold ProductTypeFactorization.variableWeight
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro constraint _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro port _
  simp

/-- Each assignment weight is its scalar/unary weight when all binary
parity factors hold, and zero otherwise. -/
theorem ProductTypeFactorization.assignmentWeight_eq
    (data : ProductTypeFactorization problem)
    (assignment : problem.Variable → Fin 2) :
    problem.assignmentWeight assignment =
      if data.Consistent problem assignment then
        (∏ constraint : problem.Constraint, data.scalar constraint) *
          (∏ vertex : problem.Variable,
            data.variableWeight problem vertex (assignment vertex))
      else 0 := by
  classical
  have hrelations :
      (∏ constraint : problem.Constraint,
        if ∀ relation ∈ data.relations constraint,
            relation.Holds (problem.localAssignment assignment constraint)
          then (1 : K) else 0) =
        if data.Consistent problem assignment then 1 else 0 := by
    by_cases h : data.Consistent problem assignment
    · rw [ite_eq_left h]
      apply Finset.prod_eq_one
      intro constraint _
      exact ite_eq_left (h constraint)
    · rw [ite_eq_right h]
      change ¬ ∀ constraint : problem.Constraint,
        ∀ relation ∈ data.relations constraint,
          relation.Holds (problem.localAssignment assignment constraint) at h
      obtain ⟨constraint, hconstraint⟩ := not_forall.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ constraint)
      exact ite_eq_right hconstraint
  calc
    problem.assignmentWeight assignment =
        (∏ constraint : problem.Constraint, data.scalar constraint) *
          (∏ constraint : problem.Constraint,
            ∏ port : Fin (problem.arity constraint),
              data.unary constraint port
                (assignment (problem.variableAt constraint port))) *
          (∏ constraint : problem.Constraint,
            if ∀ relation ∈ data.relations constraint,
                relation.Holds (problem.localAssignment assignment constraint)
              then (1 : K) else 0) := by
        unfold WeightedInstance.assignmentWeight
        simp_rw [data.signature_eq]
        simp only [Finset.prod_mul_distrib]
        ac_rfl
    _ = _ := by
      rw [productType_unary_reindex problem data assignment, hrelations]
      split_ifs <;> simp

/-- The CSP value is a weighted sum over the solutions of the global
parity system, including isolated variables and nullary constraints. -/
theorem ProductTypeFactorization.partitionFunction_eq
    (data : ProductTypeFactorization problem) :
    problem.partitionFunction =
      (∏ constraint : problem.Constraint, data.scalar constraint) *
        ∑ assignment ∈ Finset.univ.filter (data.Consistent problem),
          ∏ vertex : problem.Variable,
            data.variableWeight problem vertex (assignment vertex) := by
  classical
  unfold WeightedInstance.partitionFunction
  simp_rw [data.assignmentWeight_eq problem]
  rw [Finset.sum_filter]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  split_ifs <;> simp

end SymPlGH.Problem.CSP
