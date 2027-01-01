module

public import SymPlGH.Bridge.Map.MapNumericVertexOrbitIndicator
public import SymPlGH.Core.Finite.FiniteRootedTreeIncidence
public import SymPlGH.Source.Map.MapPhysicalEdgeRelation
public import SymPlGH.Bridge.Map.MapTreeCotreeCertificate
public import SymPlGH.Bridge.Map.MapNumericVertexCrossingTree
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
public import SymPlGH.Source.Map.MapOrbitPortListLast

/-!
# Parent-last cyclic rows of a rooted primal tree

At each nonroot vertex, start the physical rotation row just after
the dart of its parent edge. The parent dart is then the final slot.
The row lists exactly that vertex's physical darts in cyclic order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The dart of a vertex on the edge to its parent. -/
def MapTreeCotreeCertificate.primalParentDart
    (vertex : NumericMapVertex code) : Fin code.dartCount :=
  code.pairing (certificate.primalDart vertex)

/-- The darts of a vertex in cyclic order, ending at the parent dart. -/
noncomputable def MapTreeCotreeCertificate.primalVertexRow
    (vertex : NumericMapVertex code) : List (Fin code.dartCount) :=
  orbitPortList (code.rotationPermutation hwell)
    ((code.rotationPermutation hwell)
      (certificate.primalParentDart vertex))

end SymPlGH.Bridge
