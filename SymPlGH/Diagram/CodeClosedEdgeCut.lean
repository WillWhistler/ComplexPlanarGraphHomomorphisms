module

public import SymPlGH.Diagram.CodeOperations

/-!
# Cut one numeric edge into two ordered boundary legs

The selected old flag and its mate remain at their original vertex
ports. Two fresh boundary flags are paired with them, replacing their
old mutual pairing. Every other flag, vertex, port and old boundary
remains in the same order. This is the structural operation needed to
splice a two-port actual parity gadget into a closed edge.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Pairing table after cutting the edge containing `selected`. The
new boundary flag `0` pairs with `selected`; new boundary flag `1`
pairs with the former mate of `selected`. -/
def cutEdgePairing (code : ShapeCode)
    (selected : Fin code.flag_count) :
    Fin (code.flag_count + 2) → Fin (code.flag_count + 2) :=
  Fin.addCases
    (fun old =>
      if old = selected then
        Fin.natAdd code.flag_count (0 : Fin 2)
      else if old = code.pairing selected then
        Fin.natAdd code.flag_count (1 : Fin 2)
      else Fin.castAdd 2 (code.pairing old))
    (fun fresh =>
      if fresh = 0 then Fin.castAdd 2 selected
      else Fin.castAdd 2 (code.pairing selected))

/-- Cut the selected edge and append its two exposed ends as the final
two boundary ports. The original vertex port flags are unchanged. -/
def cutEdge (code : ShapeCode)
    (selected : Fin code.flag_count) : ShapeCode where
  flag_count := code.flag_count + 2
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount + 2
  attach := Fin.addCases
    (fun old => (code.attach old).map id (Fin.castAdd 2))
    (fun fresh => Sum.inr (Fin.natAdd code.boundaryCount fresh))
  pairing := cutEdgePairing code selected
  arity := code.arity
  portFlag := fun vertex port => Fin.castAdd 2 (code.portFlag vertex port)
  boundaryFlag := Fin.addCases
    (fun old => Fin.castAdd 2 (code.boundaryFlag old))
    (fun fresh => Fin.natAdd code.flag_count fresh)
  circles := code.circles

/-- Cutting an edge adds two flags. -/
@[simp] theorem cutEdge_flagCount
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).flag_count = code.flag_count + 2 := rfl

/-- Cutting an edge keeps the vertices. -/
@[simp] theorem cutEdge_vertexCount
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).vertexCount = code.vertexCount := rfl

/-- Cutting an edge adds two boundary ports. -/
@[simp] theorem cutEdge_boundaryCount
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).boundaryCount = code.boundaryCount + 2 := rfl

/-- Cutting an edge keeps the circle count. -/
@[simp] theorem cutEdge_circles
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).circles = code.circles := rfl

/-- Cutting an edge keeps the arities. -/
@[simp] theorem cutEdge_arity
    (code : ShapeCode) (selected : Fin code.flag_count)
    (vertex : Fin code.vertexCount) :
    (code.cutEdge selected).arity vertex = code.arity vertex := rfl

/-- Cutting an edge keeps the port flags. -/
@[simp] theorem cutEdge_portFlag
    (code : ShapeCode) (selected : Fin code.flag_count)
    (vertex : Fin code.vertexCount) (port : Fin (code.arity vertex)) :
    (code.cutEdge selected).portFlag vertex port =
      Fin.castAdd 2 (code.portFlag vertex port) := rfl

/-- Cutting an edge keeps the old boundary flags. -/
@[simp] theorem cutEdge_boundaryFlag_old
    (code : ShapeCode) (selected : Fin code.flag_count)
    (boundary : Fin code.boundaryCount) :
    (code.cutEdge selected).boundaryFlag (Fin.castAdd 2 boundary) =
      Fin.castAdd 2 (code.boundaryFlag boundary) := by
  simp [cutEdge]

/-- After cutting the edge at `selected`, the fresh boundary point `fresh` (numbered after the old
    boundary points) carries the fresh flag `fresh` (numbered after the old flags). -/
@[simp] theorem cutEdge_boundaryFlag_fresh
    (code : ShapeCode) (selected : Fin code.flag_count)
    (fresh : Fin 2) :
    (code.cutEdge selected).boundaryFlag
        (Fin.natAdd code.boundaryCount fresh) =
      Fin.natAdd code.flag_count fresh := by
  simp [cutEdge]

/-- After cutting the edge at `selected`, the flag `selected` is paired with the first fresh flag. -/
@[simp] theorem cutEdge_pairing_selected
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).pairing (Fin.castAdd 2 selected) =
      Fin.natAdd code.flag_count (0 : Fin 2) := by
  simp [cutEdge, cutEdgePairing]

/-- After cutting the edge at `selected`, the first fresh flag is paired with `selected`. -/
@[simp] theorem cutEdge_pairing_fresh_zero
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).pairing
        (Fin.natAdd code.flag_count (0 : Fin 2)) =
      Fin.castAdd 2 selected := by
  simp [cutEdge, cutEdgePairing]

/-- The second fresh flag is paired with the partner of the cut flag. -/
@[simp] theorem cutEdge_pairing_fresh_one
    (code : ShapeCode) (selected : Fin code.flag_count) :
    (code.cutEdge selected).pairing
        (Fin.natAdd code.flag_count (1 : Fin 2)) =
      Fin.castAdd 2 (code.pairing selected) := by
  simp [cutEdge, cutEdgePairing]

end SymPlGH.Diagram.ShapeCode
