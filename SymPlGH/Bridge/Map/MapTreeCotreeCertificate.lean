module

public import SymPlGH.Bridge.Map.MapNumericVertexCrossingTree
public import SymPlGH.Source.Map.MapPhysicalEdgeRelation
public import SymPlGH.Core.Finite.FiniteGroupRootedGaugeEquiv

/-!
# A physical tree-cotree certificate for a finite map

The primal and face trees select actual paired darts. Disjointness
and coverage say that every physical edge belongs to exactly one of
the two trees, including loop and parallel edges. The certificate is
the input to the residual-charge conversion in a face-gauge chart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

/-- Rooted primal and face trees whose selected physical edges are
disjoint. On a plane map, their edge counts force coverage. -/
structure MapDisjointTreeCotree
    (code : MapCode) (hwell : code.WellFormed) where
  primal : RankedRootedTree (NumericMapVertex code)
  primalDart : NumericMapVertex code → Fin code.dartCount
  primalBefore : ∀ vertex, vertex ≠ primal.root →
    numericVertexBefore code hwell (primalDart vertex) =
      primal.parent vertex
  primalAfter : ∀ vertex, vertex ≠ primal.root →
    numericVertexAfter code hwell (primalDart vertex) = vertex
  dual : RankedRootedTree (NumericFace code)
  dualDart : NumericFace code → Fin code.dartCount
  dualBefore : ∀ face, face ≠ dual.root →
    numericFaceBefore code hwell (dualDart face) =
      dual.parent face
  dualAfter : ∀ face, face ≠ dual.root →
    numericFaceAfter code hwell (dualDart face) = face
  disjoint : ∀ vertex, vertex ≠ primal.root →
    ∀ face, face ≠ dual.root →
      ¬code.SamePhysicalEdge
        (primalDart vertex) (dualDart face)

/-- A disjoint pair of rooted trees with explicit coverage of every
physical edge. -/
structure MapTreeCotreeCertificate
    (code : MapCode) (hwell : code.WellFormed)
    extends MapDisjointTreeCotree code hwell where
  cover : ∀ dart : Fin code.dartCount,
    (∃ vertex, vertex ≠ primal.root ∧
      code.SamePhysicalEdge dart (primalDart vertex)) ∨
    (∃ face, face ≠ dual.root ∧
      code.SamePhysicalEdge dart (dualDart face))

namespace MapDisjointTreeCotree

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapDisjointTreeCotree code hwell)

end MapDisjointTreeCotree

namespace MapTreeCotreeCertificate

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The dart lies on the primal tree edge of some non-root vertex. -/
def IsPrimalDart (dart : Fin code.dartCount) : Prop :=
  ∃ vertex, vertex ≠ certificate.primal.root ∧
    code.SamePhysicalEdge dart (certificate.primalDart vertex)

end MapTreeCotreeCertificate

end SymPlGH.Bridge
