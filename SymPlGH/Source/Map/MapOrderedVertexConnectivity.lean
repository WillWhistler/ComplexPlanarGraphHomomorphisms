module

public import SymPlGH.Source.Map.MapOrderedShapePresentation
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk

/-!
# Vertex connectivity in an ordered map presentation

The official map's `Connected` predicate is about darts and their
rotation/pairing walks. An ordered presentation also exposes its
vertices and physical edges. Every rotation step stays at one vertex;
every pairing step follows one physical edge. Hence dart connectivity
projects to connectivity of all vertices occupied by darts.

Zero-arity vertices have no dart representative, so this theorem does
not assert their connectivity.
-/

@[expose] public section

namespace SymPlGH.Source.MapOrderedShapePresentation

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)

/-- The vertex containing a dart of the closed ordered map. -/
def vertexOf (dart : Fin code.dartCount) :
    Fin presentation.vertexCount :=
  (presentation.flagEquiv.symm dart).1

/-- The vertex of the flag of a port is that port's vertex. -/
@[simp] theorem vertexOf_flagEquiv
    (vertex : Fin presentation.vertexCount)
    (port : Fin (presentation.arity vertex)) :
    presentation.vertexOf (presentation.flagEquiv ⟨vertex, port⟩) =
      vertex := by
  simp [vertexOf]

end SymPlGH.Source.MapOrderedShapePresentation
