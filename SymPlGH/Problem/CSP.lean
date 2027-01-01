module

public import SymPlGH.Core.TensorNetwork
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Ring.Semiconj

/-!
# Constraint-satisfaction presentations

This module gives weighted and relational CSP their native finite-variable
semantics, then proves that both presentations translate exactly to the
common tensor-network partition function.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators

universe u

/-- A closed weighted CSP instance on a homogeneous finite domain.  Repeated
variables in a constraint scope are allowed. -/
structure WeightedInstance (R : Type u) (domainCardinality : ℕ) where
  /-- Variables receiving domain values. -/
  Variable : Type
  /-- Constraint occurrences. -/
  Constraint : Type
  /-- The variable set is finite. -/
  [variableFintype : Fintype Variable]
  /-- Variable equality is decidable. -/
  [variableDecidableEq : DecidableEq Variable]
  /-- The constraint-occurrence set is finite. -/
  [constraintFintype : Fintype Constraint]
  /-- Ordered arity of each constraint occurrence. -/
  arity : Constraint → ℕ
  /-- Weight placed at each occurrence. -/
  signature :
    (constraint : Constraint) →
      Signature R domainCardinality (arity constraint)
  /-- Variable occupying each ordered constraint position. -/
  variableAt :
    (constraint : Constraint) →
      Fin (arity constraint) → Variable

attribute [instance] WeightedInstance.variableFintype
  WeightedInstance.variableDecidableEq
  WeightedInstance.constraintFintype

namespace WeightedInstance

variable {R : Type u} {domainCardinality : ℕ}

/-- Ordered local assignment seen by one constraint occurrence. -/
def localAssignment
    (problem : WeightedInstance R domainCardinality)
    (assignment : problem.Variable → Domain domainCardinality)
    (constraint : problem.Constraint) :
    Assignment domainCardinality (problem.arity constraint) :=
  fun port => assignment (problem.variableAt constraint port)

/-- Product of all constraint weights under one variable assignment. -/
def assignmentWeight [CommMonoid R]
    (problem : WeightedInstance R domainCardinality)
    (assignment : problem.Variable → Domain domainCardinality) : R :=
  ∏ constraint : problem.Constraint,
    problem.signature constraint
      (problem.localAssignment assignment constraint)

/-- Native weighted-CSP partition function. -/
def partitionFunction [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) : R :=
  ∑ assignment : problem.Variable → Domain domainCardinality,
    problem.assignmentWeight assignment

/-- Translate a weighted CSP instance into the common closed tensor-network
semantics. -/
def toTensorNetwork
    (problem : WeightedInstance R domainCardinality) :
    SymPlGH.Instance R domainCardinality where
  Vertex := problem.Constraint
  InternalVariable := problem.Variable
  arity := problem.arity
  signature := problem.signature
  variableAt := fun constraint port =>
    Sum.inl (problem.variableAt constraint port)

/-- Translation to the common tensor-network semantics preserves the
partition function exactly. -/
theorem evaluate_toTensorNetwork [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) :
    SymPlGH.Instance.evaluate problem.toTensorNetwork =
      problem.partitionFunction := by
  rfl

end WeightedInstance

/-- A closed relational decision-CSP instance. -/
structure DecisionInstance (domainCardinality : ℕ) where
  /-- Variables receiving domain values. -/
  Variable : Type
  /-- Constraint occurrences. -/
  Constraint : Type
  /-- The variable set is finite. -/
  [variableFintype : Fintype Variable]
  /-- Variable equality is decidable. -/
  [variableDecidableEq : DecidableEq Variable]
  /-- The constraint-occurrence set is finite. -/
  [constraintFintype : Fintype Constraint]
  /-- Ordered arity of each relation occurrence. -/
  arity : Constraint → ℕ
  /-- Relation placed at each occurrence. -/
  relation :
    (constraint : Constraint) →
      Assignment domainCardinality (arity constraint) → Prop
  /-- Each finite relation is decidable. -/
  relationDecidable :
    (constraint : Constraint) →
      DecidablePred (relation constraint)
  /-- Variable occupying each ordered constraint position. -/
  variableAt :
    (constraint : Constraint) →
      Fin (arity constraint) → Variable

attribute [instance] DecisionInstance.variableFintype
  DecisionInstance.variableDecidableEq
  DecisionInstance.constraintFintype

namespace DecisionInstance

variable {domainCardinality : ℕ}

/-- Ordered local assignment seen by one relation occurrence. -/
def localAssignment
    (problem : DecisionInstance domainCardinality)
    (assignment : problem.Variable → Domain domainCardinality)
    (constraint : problem.Constraint) :
    Assignment domainCardinality (problem.arity constraint) :=
  fun port => assignment (problem.variableAt constraint port)

/-- A variable assignment satisfies every relation occurrence. -/
def Satisfies
    (problem : DecisionInstance domainCardinality)
    (assignment : problem.Variable → Domain domainCardinality) : Prop :=
  ∀ constraint,
    problem.relation constraint
      (problem.localAssignment assignment constraint)

/-- Satisfaction of a finite relational instance is decidable. -/
instance instDecidableSatisfies
    (problem : DecisionInstance domainCardinality)
    (assignment : problem.Variable → Domain domainCardinality) :
    Decidable (problem.Satisfies assignment) := by
  unfold Satisfies
  letI :
      ∀ constraint,
        Decidable
          (problem.relation constraint
            (problem.localAssignment assignment constraint)) :=
    fun constraint =>
      problem.relationDecidable constraint
        (problem.localAssignment assignment constraint)
  infer_instance

/-- Native decision predicate: at least one satisfying assignment exists. -/
def IsSatisfiable
    (problem : DecisionInstance domainCardinality) : Prop :=
  ∃ assignment, problem.Satisfies assignment

/-- Satisfiability is decidable by exhaustive finite search at the semantic
layer. -/
instance instDecidableIsSatisfiable
    (problem : DecisionInstance domainCardinality) :
    Decidable problem.IsSatisfiable := by
  unfold IsSatisfiable
  infer_instance

/-- Exact number of satisfying assignments. -/
def solutionCount
    (problem : DecisionInstance domainCardinality) : ℕ :=
  Fintype.card
    { assignment : problem.Variable → Domain domainCardinality //
      problem.Satisfies assignment }

/-- Natural-valued indicator signature of one relation occurrence. -/
def indicatorSignature
    (problem : DecisionInstance domainCardinality)
    (constraint : problem.Constraint) :
    Signature ℕ domainCardinality (problem.arity constraint) :=
  letI := problem.relationDecidable constraint
  fun assignment =>
    if problem.relation constraint assignment then 1 else 0

/-- Regard a relational CSP as a natural-valued tensor network of indicator
signatures. -/
def toTensorNetwork
    (problem : DecisionInstance domainCardinality) :
    SymPlGH.Instance ℕ domainCardinality where
  Vertex := problem.Constraint
  InternalVariable := problem.Variable
  arity := problem.arity
  signature := problem.indicatorSignature
  variableAt := fun constraint port =>
    Sum.inl (problem.variableAt constraint port)

/-- The product of relation indicators is one exactly on satisfying
assignments and zero otherwise. -/
theorem assignmentWeight_indicator
    (problem : DecisionInstance domainCardinality)
    (assignment : problem.Variable → Domain domainCardinality) :
    problem.toTensorNetwork.assignmentWeight assignment
        SymPlGH.Instance.emptyBoundary =
      if problem.Satisfies assignment then 1 else 0 := by
  by_cases hsatisfies : problem.Satisfies assignment
  · rw [ite_eq_left hsatisfies]
    unfold OpenInstance.assignmentWeight
    apply Finset.prod_eq_one
    intro constraint _
    letI := problem.relationDecidable constraint
    change
      (if problem.relation constraint
          (problem.localAssignment assignment constraint) then 1 else 0) =
        1
    rw [ite_eq_left (hsatisfies constraint)]
  · rw [ite_eq_right hsatisfies]
    unfold Satisfies at hsatisfies
    push Not at hsatisfies
    obtain ⟨constraint, hconstraint⟩ := hsatisfies
    letI := problem.relationDecidable constraint
    unfold OpenInstance.assignmentWeight
    apply Finset.prod_eq_zero (Finset.mem_univ constraint)
    change
      (if problem.relation constraint
          (problem.localAssignment assignment constraint) then 1 else 0) =
        0
    rw [ite_eq_right hconstraint]

/-- The natural tensor-network partition function is exactly the relational
CSP solution count. -/
theorem evaluate_toTensorNetwork
    (problem : DecisionInstance domainCardinality) :
    SymPlGH.Instance.evaluate problem.toTensorNetwork =
      problem.solutionCount := by
  unfold solutionCount
  rw [Fintype.card_subtype]
  unfold SymPlGH.Instance.evaluate OpenInstance.tensor
  trans
    ∑ assignment : problem.Variable → Domain domainCardinality,
      if problem.Satisfies assignment then 1 else 0
  · apply Finset.sum_congr rfl
    intro assignment _
    exact problem.assignmentWeight_indicator assignment
  · simp

end DecisionInstance

end SymPlGH.Problem.CSP
