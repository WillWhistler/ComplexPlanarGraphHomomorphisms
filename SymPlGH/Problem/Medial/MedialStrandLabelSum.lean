module

public import SymPlGH.Problem.Medial.MedialStrandFiberSum
public import SymPlGH.Source.Map.MapPhysicalEdgeRelation

/-!
# Boolean labels on the medial strand quotient

The strand-component quotient is the finite set of straight-ahead
circuits. Its Boolean labels are linearly equivalent to port functions
invariant under the two strand moves. The weighted two-to-one formula
can therefore be stated directly as a sum over medial strands.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open scoped Classical BigOperators

noncomputable section

/-- The finite set of straight-ahead medial strands. -/
abbrev Strand
    (code : MapCode) (hwell : code.WellFormed) :=
  (strandSystem code hwell).ComponentQuotient

end
end SymPlGH.Medial
