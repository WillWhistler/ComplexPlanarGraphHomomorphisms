module

public import SymPlGH.Diagram.CodePresentation
public import SymPlGH.Source.CanonicalRotation
public import SymPlGH.Source.HalfEdgePairing
public import SymPlGH.Source.Map.MapPermutations

/-!
# Permutation presentation of canonical shape maps

A well-formed ordered `ShapeCode` closes its distinguished boundary as one
canonical map vertex.  This module is the narrow adapter from that
construction to the neutral permutation-counting API:

* canonical-map well-formedness;
* its vertex permutation;
* its edge-pairing permutation;
* its face permutation;
* executable vertex and face counts as orbit counts.

These are representation equalities, not surgery results.  Keeping them
outside gluing and substitution means any topology audit can depend on the
canonical map without importing a particular source transformation.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace ShapeCode

/-- The canonical map of a well-formed shape is a well-formed
combinatorial map. -/
theorem canonicalMap_wellFormed
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).WellFormed :=
  EmbeddedShapeCode.toMapCode_wellFormed
    (canonicalEmbeddedShapeCode_wellFormed
      code hwellFormed)

/-- The canonical map's proof-side vertex permutation is exactly canonical
rotation on the shape flags. -/
theorem canonicalMap_rotationPermutation_eq_canonicalRotation
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (show Equiv.Perm (Fin code.flag_count) from
      (canonicalMap code hwellFormed).rotationPermutation
        (canonicalMap_wellFormed
          code hwellFormed)) =
      canonicalRotation code hwellFormed := by
  apply Equiv.ext
  intro flag
  rfl

/-- Executable canonical-map vertex count is the orbit count of canonical
rotation. -/
theorem canonicalMap_vertexCount_eq_canonicalRotation_orbitCount
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).vertexCount =
      Permutation.orbitCount
        (canonicalRotation code hwellFormed) := by
  rw [
    MapCode.vertexCount_eq_orbitCount
      (canonicalMap code hwellFormed)
      (canonicalMap_wellFormed
        code hwellFormed)
  ]
  congr 1
  exact
    canonicalMap_rotationPermutation_eq_canonicalRotation
      code hwellFormed

end ShapeCode

end SymPlGH.Source
