module

public import SymPlGH.Problem.CSP
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Portwise unary replacement in weighted CSP semantics

Replace each constraint table by another table and add one unary
constraint at each ordered port of the old occurrence. The unary
constraint shares the old variable; repeated variables are retained.
This is the source-level operation used by Cai–Fu Corollary 7.6.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators

variable {R : Type*} {d : ℕ}

/-- Replace every local table and place a unary occurrence on each
ordered port of the same CSP variable. -/
def WeightedInstance.portwiseUnaryRewrite
    (problem : WeightedInstance R d)
    (replacement : (c : problem.Constraint) →
      Signature R d (problem.arity c))
    (probe : (c : problem.Constraint) →
      Fin (problem.arity c) → Domain d → R) :
    WeightedInstance R d where
  Variable := problem.Variable
  Constraint := problem.Constraint ⊕
    ((c : problem.Constraint) × Fin (problem.arity c))
  variableFintype := problem.variableFintype
  variableDecidableEq := problem.variableDecidableEq
  constraintFintype := inferInstance
  arity := fun
    | .inl c => problem.arity c
    | .inr _ => 1
  signature := fun
    | .inl c => replacement c
    | .inr ⟨c, port⟩ =>
        fun states => probe c port (states 0)
  variableAt := fun
    | .inl c => problem.variableAt c
    | .inr ⟨c, port⟩ =>
        fun _ => problem.variableAt c port

/-- A local product identity gives an exact global assignment-weight
identity. The multiplier is fixed per source occurrence. -/
theorem WeightedInstance.portwiseUnaryRewrite_assignmentWeight
    [CommMonoid R]
    (problem : WeightedInstance R d)
    (replacement : (c : problem.Constraint) →
      Signature R d (problem.arity c))
    (probe : (c : problem.Constraint) →
      Fin (problem.arity c) → Domain d → R)
    (multiplier : problem.Constraint → R)
    (hlocal : ∀ (c : problem.Constraint)
      (states : Fin (problem.arity c) → Domain d),
        replacement c states *
            (∏ port : Fin (problem.arity c),
              probe c port (states port)) =
          multiplier c * problem.signature c states)
    (assignment : problem.Variable → Domain d) :
    (problem.portwiseUnaryRewrite replacement probe).assignmentWeight
        assignment =
      (∏ c : problem.Constraint, multiplier c) *
        problem.assignmentWeight assignment := by
  unfold WeightedInstance.assignmentWeight
  change (∏ item : problem.Constraint ⊕
      ((c : problem.Constraint) × Fin (problem.arity c)),
      (problem.portwiseUnaryRewrite replacement probe).signature item
        ((problem.portwiseUnaryRewrite replacement probe).localAssignment
          assignment item)) = _
  rw [Fintype.prod_sum_type]
  rw [Fintype.prod_sigma]
  change (∏ c : problem.Constraint,
      replacement c (problem.localAssignment assignment c)) *
      (∏ c : problem.Constraint,
        ∏ port : Fin (problem.arity c),
          probe c port
            ((problem.localAssignment assignment c) port)) = _
  rw [← Finset.prod_mul_distrib]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib]

/-- The corresponding exact source partition-function relation. -/
theorem WeightedInstance.portwiseUnaryRewrite_partitionFunction
    [CommSemiring R]
    (problem : WeightedInstance R d)
    (replacement : (c : problem.Constraint) →
      Signature R d (problem.arity c))
    (probe : (c : problem.Constraint) →
      Fin (problem.arity c) → Domain d → R)
    (multiplier : problem.Constraint → R)
    (hlocal : ∀ (c : problem.Constraint)
      (states : Fin (problem.arity c) → Domain d),
        replacement c states *
            (∏ port : Fin (problem.arity c),
              probe c port (states port)) =
          multiplier c * problem.signature c states) :
    (problem.portwiseUnaryRewrite replacement probe).partitionFunction =
      (∏ c : problem.Constraint, multiplier c) *
        problem.partitionFunction := by
  calc
    (problem.portwiseUnaryRewrite replacement probe).partitionFunction =
        ∑ assignment : problem.Variable → Domain d,
          (∏ c : problem.Constraint, multiplier c) *
            problem.assignmentWeight assignment := by
              unfold WeightedInstance.partitionFunction
              apply Finset.sum_congr rfl
              intro assignment _
              exact problem.portwiseUnaryRewrite_assignmentWeight
                replacement probe multiplier hlocal assignment
    _ = _ := by
      change (∑ assignment : problem.Variable → Domain d,
          (∏ c : problem.Constraint, multiplier c) *
            problem.assignmentWeight assignment) =
        (∏ c : problem.Constraint, multiplier c) *
          (∑ assignment : problem.Variable → Domain d,
            problem.assignmentWeight assignment)
      rw [Finset.mul_sum]

end SymPlGH.Problem.CSP
