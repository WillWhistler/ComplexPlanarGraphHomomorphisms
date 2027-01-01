module

public import SymPlGH.Source.Map.MapFaceDualCode

/-!
# Vertex and face counts under the map face dual

The face-dual map retains the dart pairing and uses the old face
successor as its vertex rotation. Its face successor is the old
vertex rotation because the pairing is an involution.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- The face rotation of the face dual code is the rotation of the original code. -/
@[simp] theorem faceDualCode_faceRotation
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    code.faceDualCode.faceRotation dart = code.rotation dart := by
  change code.rotation (code.pairing (code.pairing dart)) =
    code.rotation dart
  rw [hwell.2.1 dart]

/-- The face dual has one vertex per face. -/
@[simp] theorem faceDualCode_vertexCount
    (code : MapCode) :
    code.faceDualCode.vertexCount = code.faceCount := rfl

/-- The face dual has as many faces as the original has vertices. -/
@[simp] theorem faceDualCode_faceCount
    (code : MapCode) (hwell : code.WellFormed) :
    code.faceDualCode.faceCount = code.vertexCount := by
  have hrotation : code.faceDualCode.faceRotation =
      code.rotation :=
    funext (code.faceDualCode_faceRotation hwell)
  unfold faceCount vertexCount
  rw [hrotation]
  rfl

/-- The face dual has the same edges. -/
@[simp] theorem faceDualCode_edgeCount
    (code : MapCode) :
    code.faceDualCode.edgeCount = code.edgeCount := rfl

end SymPlGH.Source.MapCode
