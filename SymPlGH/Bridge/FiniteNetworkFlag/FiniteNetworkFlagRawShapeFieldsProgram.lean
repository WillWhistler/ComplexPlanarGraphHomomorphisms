module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant

/-!
# Reading a raw-backed closed shape as physical table words

The raw-backed encoding of a typed `ShapeCode` is byte-for-byte the
framed list of its raw fields. Reinterpreting those same bits exposes
the pairing, attachment and ordered port tables to the standard-TM2
framed-list programs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteNetworkFlagRawShapeFieldsProgram.LN := listBitEncoding natBitEncoding
open FiniteNetworkFlagRawShapeFieldsProgram
abbrev FiniteNetworkFlagRawShapeFieldsProgram.LLN := listBitEncoding LN

/-- Reinterpret a shape word as its exact eight-field header and
ordered vertex-port suffix, without changing any encoded bit. -/
noncomputable def finiteNetworkShapeFieldsProgram :
    Program ShapeCode (List (List ℕ))
      ShapeCode.rawBackedBitEncoding LLN where
  run code := (RawShapeCode.ofShapeCode code).serialise
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).serialise)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).serialise)
      (raw := (Program.identity LLN).outputSize)
    · intro code
      rfl
    · intro code
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).serialise)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).serialise)
      (raw := (Program.identity LLN).polytime)
    · intro code
      rfl
    · intro code
      rfl

/-- The shape fields program returns the serialisation of the raw shape code of `code`. -/
@[simp] theorem finiteNetworkShapeFieldsProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeFieldsProgram.run code =
      (RawShapeCode.ofShapeCode code).serialise := rfl

/-- Read a fixed-position raw shape field. Every typed shape has the
first eight fields, so the default is used only for malformed
generic framed input, never at this endpoint. -/
noncomputable def finiteNetworkShapeFieldProgram (field : ℕ) :
    Program ShapeCode (List ℕ)
      ShapeCode.rawBackedBitEncoding LN :=
  (selectFramedListGetD LN []).comp
    ((constant ShapeCode.rawBackedBitEncoding natBitEncoding field).fanout
      finiteNetworkShapeFieldsProgram)

/-- The field program reads a field of a shape code. -/
@[simp] theorem finiteNetworkShapeFieldProgram_run
    (field : ℕ) (code : ShapeCode) :
    (finiteNetworkShapeFieldProgram field).run code =
      (RawShapeCode.ofShapeCode code).serialise[field]?.getD [] := by
  simp [finiteNetworkShapeFieldProgram]

/-- The physical pairing entries in flag order. -/
noncomputable def finiteNetworkShapePairingProgram :
    Program ShapeCode (List ℕ)
      ShapeCode.rawBackedBitEncoding LN :=
  finiteNetworkShapeFieldProgram 5

/-- The pairing program lists the pairing of the shape. -/
@[simp] theorem finiteNetworkShapePairingProgram_run
    (code : ShapeCode) :
    finiteNetworkShapePairingProgram.run code =
      (List.ofFn code.pairing).map Fin.val := by
  simp [finiteNetworkShapePairingProgram,
    RawShapeCode.serialise, RawShapeCode.ofShapeCode]

/-- The physical attachment entries in flag order. -/
noncomputable def finiteNetworkShapeAttachmentProgram :
    Program ShapeCode (List ℕ)
      ShapeCode.rawBackedBitEncoding LN :=
  finiteNetworkShapeFieldProgram 4

/-- The attachment program lists the attachments of the shape. -/
@[simp] theorem finiteNetworkShapeAttachmentProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeAttachmentProgram.run code =
      (List.ofFn code.attach).map (fun a => RawShapeCode.attachmentCode a) := by
  simp [finiteNetworkShapeAttachmentProgram,
    RawShapeCode.serialise, RawShapeCode.ofShapeCode]

end SymPlGH.Bridge
