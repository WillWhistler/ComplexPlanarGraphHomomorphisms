module

public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListEnumerateNested
public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryVertexPartition

/-!
# Enumerating physical ports of a raw-backed labelled shape

The raw shape is a nested list with eight fixed fields followed by one port
row per vertex. We remove those fixed fields from the actual input frames and
enumerate the remaining physical rows and ports. The resulting standard TM2
works on the same raw-backed bytes as the labelled gadget constructors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev portRowsEncoding : BitEncoding (List (List ℕ)) :=
  listBitEncoding (listBitEncoding natBitEncoding)

/-- Project the physical port rows from the eight-field raw record. -/
noncomputable def rawPortRowsProgram :
    Program RawShapeCode (List (List ℕ))
      RawShapeCode.bitEncoding portRowsEncoding where
  run := RawShapeCode.portFlag
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.serialise)
      (function := RawShapeCode.portFlag)
      (fun _ => rfl)
      (fun code => by
        change portRowsEncoding.encode
          ((dropPrefixFramedList (listBitEncoding natBitEncoding) 8).run
            code.serialise) =
          portRowsEncoding.encode code.portFlag
        rw [dropPrefixFramedList_run]
        simp [RawShapeCode.serialise])
      (dropPrefixFramedList (listBitEncoding natBitEncoding) 8).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.serialise)
      (function := RawShapeCode.portFlag)
      (fun _ => rfl)
      (fun code => by
        change portRowsEncoding.encode
          ((dropPrefixFramedList (listBitEncoding natBitEncoding) 8).run
            code.serialise) =
          portRowsEncoding.encode code.portFlag
        rw [dropPrefixFramedList_run]
        simp [RawShapeCode.serialise])
      (dropPrefixFramedList (listBitEncoding natBitEncoding) 8).polytime

/-- The same raw-table projection on a typed shape with byte-identical
raw-backed encoding. -/
noncomputable def shapePortRowsProgram :
    Program ShapeCode (List (List ℕ))
      ShapeCode.rawBackedBitEncoding portRowsEncoding where
  run := fun code => (RawShapeCode.ofShapeCode code).portFlag
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).portFlag)
      (fun _ => rfl) (fun _ => rfl)
      rawPortRowsProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).portFlag)
      (fun _ => rfl) (fun _ => rfl)
      rawPortRowsProgram.polytime

/-- Number every physical port frame by its vertex and within-row index. -/
noncomputable def shapePhysicalPortPositionsProgram :
    Program ShapeCode (List (ℕ × (ℕ × ℕ)))
      ShapeCode.rawBackedBitEncoding
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))) :=
  (enumerateNestedFramedList natBitEncoding).comp shapePortRowsProgram

/-- The ordered port frames of a labelled numeric shape, with their flag
values still attached. -/
def orderedPhysicalPortFrames
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (ℕ × ℕ)) :=
  nestedFramedPositions (RawShapeCode.ofShapeCode code.shape).portFlag

/-- Every output row is the physical source row, with each original flag
converted only from `Fin` to its natural index. -/
theorem orderedPhysicalPortFrames_eq_ofFn
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    orderedPhysicalPortFrames code =
      (List.ofFn fun vertex : Fin code.shape.vertexCount =>
        List.ofFn fun port : Fin (code.shape.arity vertex) =>
          (vertex.val, (port.val,
            (code.shape.portFlag vertex port).val))).flatten := by
  simp [orderedPhysicalPortFrames, nestedFramedPositions,
    RawShapeCode.ofShapeCode, List.mapIdx_eq_ofFn]

/-- An enumerated frame is exactly one actual source port. -/
theorem orderedPhysicalPortFrames_mem_iff
    (code : LabelledCode (fun _ => Bool × ℕ))
    (entry : ℕ × (ℕ × ℕ)) :
    entry ∈ orderedPhysicalPortFrames code ↔
      ∃ vertex : Fin code.shape.vertexCount,
        ∃ port : Fin (code.shape.arity vertex),
          entry = (vertex.val, (port.val,
            (code.shape.portFlag vertex port).val)) := by
  rw [orderedPhysicalPortFrames_eq_ofFn]
  simp [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨vertex, port, h⟩
    exact ⟨vertex, port, h.symm⟩
  · rintro ⟨vertex, port, h⟩
    exact ⟨vertex, port, h.symm⟩

end SymPlGH.Bridge
