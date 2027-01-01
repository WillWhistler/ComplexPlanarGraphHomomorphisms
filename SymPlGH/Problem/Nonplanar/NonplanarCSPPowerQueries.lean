module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPProductClasses
public import SymPlGH.Core.Finite.FinitePowerSums
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Power queries for weighted CSP

Repeating every constraint occurrence `k` times leaves the variable
assignments unchanged and raises each assignment weight to the `k`-th
power. Exact partition values of these instances are finite power sums
over the distinct assignment weights. This supplies the semantic query
side of value-class interpolation. Encoding the repetition and its
polynomial machine cost are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators Matrix

variable {R : Type*} {d : ℕ}

/-- Native CSP instance with `k` copies of every constraint
occurrence. The copies share the same variables and ordered scopes. -/
def WeightedInstance.repeatConstraints
    (problem : WeightedInstance R d) (k : ℕ) :
    WeightedInstance R d where
  Variable := problem.Variable
  Constraint := Fin k × problem.Constraint
  arity c := problem.arity c.2
  signature c := problem.signature c.2
  variableAt c := problem.variableAt c.2

end SymPlGH.Problem.CSP

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix

variable {d : ℕ}

end SymPlGH.Problem
