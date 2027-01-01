module

public import SymPlGH.Core.Finite.FinitePowerSums
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerQueries

/-!
# Selective CSP power queries

One distinguished class of constraint occurrences is repeated while
all other occurrences stay in place. The `k`-th query uses `k+1`
copies of each selected occurrence, so its partition function is the
positive moment required by value-class interpolation.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators Matrix

variable {K : Type*} [Field K] {d : ℕ}

/-- Keep every original occurrence and append `k` further copies of
each selected occurrence on the same ordered variables. -/
noncomputable def WeightedInstance.repeatSelected
    (problem : WeightedInstance K d)
    (selected : problem.Constraint → Prop)
    (k : ℕ) : WeightedInstance K d := by
  classical
  exact {
    Variable := problem.Variable
    Constraint := problem.Constraint ⊕
      (Fin k × {c : problem.Constraint // selected c})
    arity := fun c => match c with
      | .inl original => problem.arity original
      | .inr duplicate => problem.arity duplicate.2.1
    signature := fun c => match c with
      | .inl original => problem.signature original
      | .inr duplicate => problem.signature duplicate.2.1
    variableAt := fun c => match c with
      | .inl original => problem.variableAt original
      | .inr duplicate => problem.variableAt duplicate.2.1
  }

end SymPlGH.Problem.CSP
