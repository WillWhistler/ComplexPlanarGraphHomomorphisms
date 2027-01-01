module

public import SymPlGH.Problem.Medial.MedialIsingProduct
public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Problem.Degree.DegreeWeighted
/-!
# Numeric graph code for the medial-strand Ising value

Numbering the strand graph and changing the two colours from `ZMod 2`
to `Fin 2` gives the standard GH value on a concrete `GraphCode`.
This is an unrestricted graph code; the strand crossing graph need not
be plane. The graph printer and its running-time bound are separate.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarCounting.Statement
open scoped Classical BigOperators

noncomputable section

/-- The symmetric two-state Ising interaction with diagonal weight one
and off-diagonal weight `weight²`. -/
def isingPresentation
    (field : ExactFieldPresentation)
    (weight : field.K) : SymPlGH.GHStatement.Presentation 2 where
  field := field
  interaction := {
    table := fun first second =>
      if first = second then 1 else weight ^ 2
    symmetric := by
      intro first second
      by_cases heq : first = second
      · simp [heq]
      · have hne : second ≠ first := Ne.symm heq
        simp [heq, hne]
  }

end
end SymPlGH.Medial
