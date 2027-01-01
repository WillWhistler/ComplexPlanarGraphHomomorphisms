module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsRawProgram

/-!
# Checked local domains become checked raw tuple rows

The source lists reduced tuples by occurrence vertex. The compiler
prints every local tuple once, with that vertex's physical index. Row
length, label bounds and self-loop equality are checked at the local
source format and then transported to the flat raw flag input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- The source's local domain frame, at one occurrence vertex. The
default is used only before the frame-length check. -/
def finiteNetworkReducedDomainAt
    (source : FiniteNetworkReducedDomainsInput)
    (vertex : Fin source.1.vertexCount) : List (List ℕ) :=
  source.2.2[vertex.val]?.getD []

/-- Local source validity. The closed shape is checked, each reduced
domain row has the occurrence's arity and uses the common physical
label alphabet, and a self-loop sees equal labels at its two ports.
The face orbit and any identification with a topological surface are
not part of these finite row conditions. -/
structure FiniteNetworkReducedDomainsValid
    (source : FiniteNetworkReducedDomainsInput) : Prop where
  shapeWell : source.1.WellFormed
  closed : source.1.boundaryCount = 0
  domainCount : source.2.2.length = source.1.vertexCount
  rowArity : ∀ vertex : Fin source.1.vertexCount,
    ∀ labels ∈ finiteNetworkReducedDomainAt source vertex,
      labels.length = source.1.arity vertex
  labelBound : ∀ vertex : Fin source.1.vertexCount,
    ∀ labels ∈ finiteNetworkReducedDomainAt source vertex,
      ∀ label ∈ labels, label < source.2.1.length
  loopLabel : ∀ wire : Fin source.1.pairingWireList.length,
    ∀ vertex : Fin source.1.vertexCount,
    ∀ labels ∈ finiteNetworkReducedDomainAt source vertex,
      (closedShapeWireEndPort source.1 shapeWell closed wire false).1 =
        (closedShapeWireEndPort source.1 shapeWell closed wire true).1 →
      vertex =
        (closedShapeWireEndPort source.1 shapeWell closed wire false).1 →
      labels[(closedShapeWireEndPort source.1 shapeWell closed
        wire false).2.val]? =
        labels[(closedShapeWireEndPort source.1 shapeWell closed
          wire true).2.val]?

end SymPlGH.Bridge
