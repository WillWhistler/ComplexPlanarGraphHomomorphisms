module

public import SymPlGH.Bridge.Map.MapNumericFaceCrossingTree
public import SymPlGH.Source.Map.MapFaceDualOrbitCounts

/-!
# A rooted crossing tree on numeric map vertices

Faces of the face-dual map are vertices of the original rotation
system. Applying the finite face-crossing-tree construction to the
face dual selects one actual paired edge to each nonroot primal
vertex. The chosen darts retain their original numbering and pairing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

/-- A numeric vertex is a numeric face of the face-dual map. -/
abbrev NumericMapVertex (code : MapCode) : Type :=
  NumericFace code.faceDualCode

/-- The vertex incident to an oriented dart. -/
def numericVertexBefore (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : NumericMapVertex code :=
  numericFaceBefore code.faceDualCode
    (code.faceDualCode_wellFormed hwell) dart

/-- The vertex across the paired edge. -/
def numericVertexAfter (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : NumericMapVertex code :=
  numericFaceAfter code.faceDualCode
    (code.faceDualCode_wellFormed hwell) dart

/-- The vertex after the paired dart is the vertex before the dart. -/
@[simp] theorem numericVertexAfter_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    numericVertexAfter code hwell (code.pairing dart) =
      numericVertexBefore code hwell dart := by
  exact numericFaceAfter_pairing code.faceDualCode
    (code.faceDualCode_wellFormed hwell) dart

end SymPlGH.Bridge
