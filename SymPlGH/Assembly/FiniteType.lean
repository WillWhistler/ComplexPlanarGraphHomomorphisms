module

public import SymPlGH.Assembly.Sheet
public import SymPlGH.FiniteType.Basic

/-!
# Physical finite raw type of an edge problem

The predicate of Section 2 at the two modes, over the
coefficient field of the edge. By `ordinaryFRT_map_iff` and
`sortedFRT_map_iff` it is unchanged under field extension.
-/

@[expose] public section

namespace SymPlGH.Assembly

open SymPlGH.FiniteType

/-- Finite raw type of the physical matrix of an edge problem. -/
def EdgeProblem.FRT : EdgeProblem → Prop
  | .ordinary P => OrdinaryFRT (Matrix.of P.interaction.table)
  | .sorted _ B => SortedFRT (Matrix.of B)

end SymPlGH.Assembly
