module

public import SymPlGH.Bridge.Map.MapCanonicalFaceNumbering
public import SymPlGH.Bridge.Map.MapNumericVertexCrossingTree
public import SymPlGH.Source.Map.MapFaceDualOrbitCounts

/-!
# Canonical finite numbering of physical vertices

Vertices are faces of the face-dual map. The face enumeration
equivalence therefore gives one finite index for each physical
vertex, and the orbit-representative program prints the same IDs
from the primal rotation table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Canonical vertex-orbit indices are equivalent to the typed
numeric vertices of a well-formed finite map. -/
noncomputable def canonicalNumericVertexEquiv
    (code : MapCode) (hwell : code.WellFormed) :
    Fin (canonicalOrbitSeeds
      (code.rotationPermutation hwell)).length ≃
        NumericMapVertex code := by
  let hdual := code.faceDualCode_wellFormed hwell
  have hpermutation :
      code.faceDualCode.facePermutation hdual =
        code.rotationPermutation hwell := by
    ext dart
    exact congrArg Fin.val
      (code.faceDualCode_faceRotation hwell dart)
  have hlength :
      (canonicalOrbitSeeds
        (code.rotationPermutation hwell)).length =
      (canonicalOrbitSeeds
        (code.faceDualCode.facePermutation hdual)).length := by
    rw [hpermutation]
    rfl
  exact (finCongr hlength).trans
    (canonicalNumericFaceEquiv code.faceDualCode hdual)

end SymPlGH.Bridge
