module

public import SymPlGH.Problem.CSP
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic.DSimpPercent

/-!
# Free variables in weighted CSP

An assignment coordinate unused by every constraint contributes one
independent choice from the domain. The partition identity below does
not require a nonempty domain, and therefore includes the zero-domain
and empty-variable cases without a division by the domain size.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators

universe u

variable {R : Type u} {d : ℕ}

/-- A variable is active when some ordered constraint port reads it. -/
def WeightedInstance.Active
    (problem : WeightedInstance R d) (v : problem.Variable) : Prop :=
  ∃ constraint : problem.Constraint,
    ∃ port : Fin (problem.arity constraint),
      problem.variableAt constraint port = v

/-- Keep exactly the variables read by constraints. The same
constraint occurrences, ordered scopes, and signature tables remain. -/
noncomputable def WeightedInstance.activePart
    (problem : WeightedInstance R d) : WeightedInstance R d := by
  classical
  exact {
    Variable := {v : problem.Variable // problem.Active v}
    Constraint := problem.Constraint
    arity := problem.arity
    signature := problem.signature
    variableAt := fun constraint port =>
      ⟨problem.variableAt constraint port,
        ⟨constraint, port, rfl⟩⟩
  }

end SymPlGH.Problem.CSP
