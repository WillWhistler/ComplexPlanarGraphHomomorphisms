module

public import SymPlGH.Bridge.CanonicalLeftPortEquiv

/-!
# Right-side edge naming under canonical recovery

The closed shape's pairing takes every original right port to the
unique left port of the same source edge. Thus the recovered true-side
edge name is the same canonical renaming already fixed on the left.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- The true-side port of an edge of a canonical closed shape. -/
def canonicalTruePort
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    RowPort code.right →
      (closedShape code hleft hright).SidePort
        (fun vertex => (closedVertexLabel code vertex).1) true
  | ⟨vertex, port⟩ =>
      ⟨⟨Fin.natAdd code.left.length vertex, by simp⟩,
        Fin.cast (by simp [closedShape, ShapeCode.closedMatching,
          closedVertexArity]) (Fin.rev port)⟩

/-- The side port flag of the canonical true port of a right row position is the `true` dart of the
    edge at that position. -/
theorem canonicalTruePort_flag
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (position : RowPort code.right) :
    (closedShape code hleft hright).sidePortFlag
      (fun vertex => (closedVertexLabel code vertex).1) true
      (canonicalTruePort code hleft hright position) =
        dartEquiv code (edgeAt code.right position, true) := by
  rcases position with ⟨vertex, port⟩
  change (closedPortFlagEquiv code hleft hright)
      ⟨Fin.natAdd code.left.length vertex,
        Fin.cast (by simp [closedVertexArity]) (Fin.rev port)⟩ = _
  rw [closedPortFlagEquiv_right]
  simp [edgeAt]

/-- The side port flag of the canonical false port of a left row position is the `false` dart of
    the edge at that position. -/
theorem canonicalFalsePort_flag
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (position : RowPort code.left) :
    (closedShape code hleft hright).sidePortFlag
      (fun vertex => (closedVertexLabel code vertex).1) false
      (canonicalFalsePort code hleft hright position) =
        dartEquiv code (edgeAt code.left position, false) := by
  rcases position with ⟨vertex, port⟩
  change (closedPortFlagEquiv code hleft hright)
      ⟨Fin.castAdd code.right.length vertex,
        Fin.cast (by simp [closedVertexArity]) (Fin.rev port)⟩ = _
  rw [closedPortFlagEquiv_left]
  simp [edgeAt]

/-- A source right port's physical mate is the false-side port
selected by the same source edge name. -/
theorem canonicalTruePort_pairedFalse
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (position : RowPort code.right) :
    let edge := edgeAt code.right position
    let leftPosition := (sidePortEquiv code.left hleft).symm edge
    let shape := closedShape code hleft hright
    let colour : Fin shape.vertexCount → Bool :=
      fun vertex => (closedVertexLabel code vertex).1
    shape.pairing (shape.sidePortFlag colour true
        (canonicalTruePort code hleft hright position)) =
      shape.sidePortFlag colour false
        (canonicalFalsePort code hleft hright leftPosition) := by
  dsimp only
  let edge := edgeAt code.right position
  let leftPosition := (sidePortEquiv code.left hleft).symm edge
  have hleftEdge : edgeAt code.left leftPosition = edge :=
    (sidePortEquiv code.left hleft).apply_symm_apply edge
  rw [canonicalTruePort_flag]
  rw [closedShape_pairing_dart]
  rw [canonicalFalsePort_flag, hleftEdge]
  rfl

end SymPlGH.Bridge
