module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphParity
public import SymPlGH.Source.Fixed.FixedPairingChordAddress
public import SymPlGH.Source.OrderedChordRegionSelection
public import SymPlGH.Source.Fixed.FixedPairingCurveComponents
public import SymPlGH.Diagram.CodeClosedPairingDartEquiv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import SymPlGH.Source.CyclicPortShift
public import SymPlGH.Source.Fixed.FixedPairingChordSwitchCriterion
public import SymPlGH.Source.Fixed.FixedPairingCurveConnectedEnds
public import SymPlGH.Source.ShapeOddBoundaryExpansion
/-!
# Each routed curve stays in its original graph component

Read the original vertex at an expanded flag. The two flags on an
added boundary edge read its one odd vertex. Every local product
move fixes this read, and an old wire follows one original edge.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.IncidenceOrdering

open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open SymPlGH.Source SymPlGH.Source.FixedPortPairing

variable {v : ℕ} {E : Type*} [Fintype E] {G : MultiGraph (Fin v) E}
  (ordering : G.IncidenceOrdering)

def dartOrigin : ordering.ExpandedDart → Fin v
  | (.inl edge,side) => G.dartVertex (edge,side)
  | (.inr odd,_) => odd.val

/-- The original vertex incident to a flag, retaining the same
vertex at both ends of each added boundary edge. -/
def originalVertexAtFlag (flag : Fin ordering.oddBoundaryShape.flag_count) : Fin v :=
  ordering.dartOrigin (ordering.expandedDartNumber.symm flag)

variable (pairing : FixedPortPairing ordering.oddBoundaryShape)

open scoped Classical

end PlanarHom.MultiGraph.IncidenceOrdering
