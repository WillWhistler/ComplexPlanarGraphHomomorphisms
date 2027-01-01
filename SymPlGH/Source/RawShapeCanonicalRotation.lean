module

public import SymPlGH.Source.CanonicalRotation
public import SymPlGH.Source.Map.MapOrderedShapePresentation
public import SymPlGH.Diagram.Encoding
public import SymPlGH.Diagram.RawVertexExcisionCorrectness
public import SymPlGH.Diagram.CodePairingWireEnumeration

/-!
# Numeric canonical rotation from closed raw shape tables

For a boundary-closed shape, the attachment table selects a vertex
port row. The canonical rotation sends the dart to its cyclic
predecessor in that row. The total numeric function uses defaults on
malformed raw tables; correctness is stated on well-formed closed
shapes.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- The canonical rotation successor of a dart, read from the closed raw shape tables. -/
def rawClosedRotationAt (raw : RawShapeCode) (dart : ℕ) : ℕ :=
  let vertex := (raw.attach[dart]?.getD 0) / 2
  let row := raw.portFlag[vertex]?.getD []
  let port := row.idxOf dart
  row[(port + row.length - 1) % row.length]?.getD 0

private theorem numeric_cyclic_prev
    {count : ℕ} (port : Fin count) :
    (port.val + count - 1) % count =
      ((finRotate count).symm port).val := by
  have hpositive : 0 < count := Nat.zero_lt_of_lt port.isLt
  rw [finRotate_symm_eq_cyclicPredecessorIndex]
  unfold cyclicPredecessorIndex
  by_cases hzero : port.val = 0
  · simp only [hzero, ↓reduceIte, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [ite_eq_right hzero]
    have hlt := port.isLt
    have hmod : (port.val + count - 1) % count = port.val - 1 := by
      have hsum : port.val + count - 1 = count + (port.val - 1) := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self]
      have hlt' : port.val - 1 < count := by omega
      simp [Nat.mod_eq_of_lt hlt']
    exact hmod

/-- The raw closed rotation sends a port flag to the previous port flag. -/
theorem rawClosedRotationAt_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    rawClosedRotationAt (RawShapeCode.ofShapeCode code)
        (code.portFlag vertex port).val =
      (code.portFlag vertex
        ((finRotate (code.arity vertex)).symm port)).val := by
  have hattach := hwell.attach_portFlag vertex port
  have hindex := RawShapeCode.idxOf_vertexPortRow_ofShapeCode
    code hwell vertex port
  have hattachment :
      ((RawShapeCode.ofShapeCode code).attach[(code.portFlag vertex port).val]?.getD 0) / 2 =
        vertex.val := by
    simp [RawShapeCode.ofShapeCode, hattach, RawShapeCode.attachmentCode]
  have hrow :
      (RawShapeCode.ofShapeCode code).portFlag[vertex.val]?.getD [] =
        (List.ofFn (code.portFlag vertex)).map Fin.val := by
    simp [RawShapeCode.ofShapeCode]
  have hindex' :
      ((List.ofFn (code.portFlag vertex)).map Fin.val).idxOf
        (code.portFlag vertex port).val = port.val := by
    simpa only [RawShapeCode.vertexPortRow_ofShapeCode] using hindex
  simp only [rawClosedRotationAt, hattachment, hrow,
    hindex', List.length_map, List.length_ofFn]
  rw [numeric_cyclic_prev port]
  simp

/-- On every flag of a closed well-formed ordered shape, numeric
rotation reconstructed from raw tables agrees with its canonical
embedded rotation. -/
theorem rawClosedRotationAt_ofShapeCode
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (dart : Fin code.flag_count) :
    rawClosedRotationAt (RawShapeCode.ofShapeCode code) dart.val =
      (canonicalRotation code hwell dart).val := by
  obtain ⟨vertex, port, hport⟩ :=
    code.closed_flag_is_port hwell hclosed dart
  subst dart
  rw [rawClosedRotationAt_port code hwell vertex port,
    canonicalRotation_port]

end SymPlGH.Source
