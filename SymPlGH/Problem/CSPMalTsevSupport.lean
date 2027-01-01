module

public import SymPlGH.Problem.CSP
public import SymPlGH.Core.MalTsevCompactness

/-!
# Mal'tsev preservation of weighted-CSP support

The support of an assignment's weight is the conjunction of the
supports of its local constraints. A common coordinatewise
polymorphism therefore preserves the global support, even when a
constraint repeats variables or has arity zero. This is the semantic
relation fed to the Dyer–Richerby witness constructor in E2.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

variable {K : Type*} [Field K] {d : ℕ}

/-- A nonzero weighted assignment satisfies every local support
constraint, and conversely. The equivalence includes the empty
constraint product. -/
theorem WeightedInstance.assignmentWeight_ne_zero_iff
    (problem : WeightedInstance K d)
    (assignment : problem.Variable → Domain d) :
    problem.assignmentWeight assignment ≠ 0 ↔
      ∀ constraint : problem.Constraint,
        problem.signature constraint
          (problem.localAssignment assignment constraint) ≠ 0 := by
  simp [WeightedInstance.assignmentWeight,
    Finset.prod_ne_zero_iff]

end SymPlGH.Problem.CSP
