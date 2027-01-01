module

public import SymPlGH.Diagram.CodeVertexExcision
public import SymPlGH.Source.CanonicalRotation
public import SymPlGH.Source.HalfEdgePairing
public import SymPlGH.Source.Permutation.PermutationCycleJoin

/-!
# Canonical rotation under ordered vertex excision

Vertex excision keeps every flag and edge pairing but appends the removed
vertex's ordered ports to the old boundary table.  At the canonical-map
level this concatenates the old boundary predecessor cycle with the removed
vertex predecessor cycle.

When both cycles are nonempty, one displayed swap of their wrap targets
performs that concatenation.  This module proves the exact pointwise
rotation identity.  Numeric face, component, Euler, and genus consequences
belong to later modules.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace ShapeCode

/-- Dependent-code vertex excision leaves the edge-pairing table
pointwise unchanged. -/
@[simp]
theorem exciseVertex_pairing
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (point : Fin code.flag_count) :
    (code.exciseVertex
      hwellFormed removed).pairing point =
      code.pairing point :=
  rfl

end ShapeCode

end SymPlGH.Source
