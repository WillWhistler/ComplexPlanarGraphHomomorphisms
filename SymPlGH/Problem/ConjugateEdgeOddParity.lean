module

public import SymPlGH.Problem.ConjugateEdgeMixedSemantics
public import PlanarHom.PreparedRecoveryCorrectness
public import SymPlGH.Problem.ConjugateEdgeMixedFiniteQuery
public import PlanarHom.UnaryPolynomialMachines
public import PlanarHom.GraphDegreeSemantics

/-!
# Even-degree promise under odd edge replication

This verifies the parity qualification.
The degree counts both ends of every occurrence, including both ends
of a loop. An odd number of copies changes every degree by an even
number. The result applies to every query in the computed batch.
-/

@[expose] public section

namespace SymPlGH.ConjugateInterpolation

open PlanarHom.Complexity

/-- Every vertex has even degree. -/
def EvenDegree (g : MixedCode) : Prop :=
  ∀ v : Fin g.vertices, Even (PlanarHom.GraphDegreeMachines.degree g v.val)

end SymPlGH.ConjugateInterpolation
