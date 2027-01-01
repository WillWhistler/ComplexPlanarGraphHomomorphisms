module

public import SymPlGH.Problem.Degree.DegreeWeighted
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.GraphDegreeSemantics
public import PlanarHom.MaterializedFieldListMachines
public import SymPlGH.Problem.EvenDegreeMachine

/-!
# Exact degree-weighted rank-one GH evaluation from local moments

The local moment is supplied as a physical polynomial-time machine
with unary degree input and exact number-field output. The graph
machine computes occurrence degrees, maps that client over the vertex
list and multiplies the resulting field words. This contract supports
degree-dependent weights without assuming arbitrary such weights are
computable.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open scoped BigOperators

/-- Erasing fixed edge labels preserves every incidence count,
including the double incidence of a loop. -/
alias publicDegree_eq_mixedDegree := SymPlGH.GHStatement.GraphCode.degree_eq_mixedDegree

end SymPlGH.GHStatement
