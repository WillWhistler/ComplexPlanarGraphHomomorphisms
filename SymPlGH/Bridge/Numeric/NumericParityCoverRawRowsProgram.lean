module

public import SymPlGH.Bridge.Numeric.NumericParityCoverPhysicalRowsProgram
public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.EncodingTransport

/-!
# Costed parity-cover tables from a raw-backed shape and effective mates

The raw record already stores one attachment and edge partner per flag.
Its nested-list encoding is literally the encoding of its serialization,
so an identity machine exposes the serialized fields. Fixed row selectors
read attachment and edge rows; the supplied effective mate row completes
the input to the certified parity-cover table producer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericParityCoverRawRowsProgram.N := natBitEncoding
open NumericParityCoverRawRowsProgram
abbrev NumericParityCoverRawRowsProgram.Row := listBitEncoding N
abbrev NumericParityCoverRawRowsProgram.Rows := listBitEncoding Row
abbrev NumericParityCoverRawRowsProgram.Tables := prodBitEncoding Row Row
abbrev NumericParityCoverRawRowsProgram.RawInput :=
  prodBitEncoding RawShapeCode.bitEncoding Row
abbrev TypedInput :=
  prodBitEncoding ShapeCode.rawBackedBitEncoding Row

/-- The identity bit machine exposes the raw shape's literal nested-list
serialization without computing or trusting semantic fields. -/
noncomputable def numericRawShapeSerialiseProgram :
    Program RawShapeCode (List (List ℕ))
      RawShapeCode.bitEncoding Rows where
  run := RawShapeCode.serialise
  outputSize :=
    PolynomialOutputSize.transport_encoding
      RawShapeCode.serialise RawShapeCode.serialise
      (by intro raw; rfl) (by intro raw; rfl)
      (Program.identity Rows).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      RawShapeCode.serialise RawShapeCode.serialise
      (by intro raw; rfl) (by intro raw; rfl)
      (Program.identity Rows).polytime

/-- Select one fixed field of the raw nested-list record, with the empty
row as a total default for malformed serializations. -/
noncomputable def numericRawShapeFieldProgram (field : ℕ) :
    Program RawShapeCode (List ℕ)
      RawShapeCode.bitEncoding Row := by
  let row : Program _ _ Rows Row :=
    (selectFramedListGetD Row []).comp
      ((constant Rows N field).fanout
        (Program.identity Rows))
  exact row.comp numericRawShapeSerialiseProgram

/-- The field program reads a field of the serialised shape. -/
@[simp] theorem numericRawShapeFieldProgram_run
    (field : ℕ) (raw : RawShapeCode) :
    (numericRawShapeFieldProgram field).run raw =
      raw.serialise[field]?.getD [] := rfl

/-- Field four of the serialised shape is the attachment table. -/
@[simp] theorem numericRawShape_attachProgram_run
    (raw : RawShapeCode) :
    (numericRawShapeFieldProgram 4).run raw = raw.attach := by
  simp [RawShapeCode.serialise]

/-- Field five of the serialised shape is the pairing table. -/
@[simp] theorem numericRawShape_pairingProgram_run
    (raw : RawShapeCode) :
    (numericRawShapeFieldProgram 5).run raw = raw.pairing := by
  simp [RawShapeCode.serialise]

/-- Standard-TM2 producer for the two complete parity-cover rows from
the raw shape and an explicitly supplied effective physical mate row. -/
noncomputable def numericParityCoverRawRowsProgram :
    Program (RawShapeCode × List ℕ) (List ℕ × List ℕ)
      RawInput Tables := by
  let raw : Program _ _ RawInput RawShapeCode.bitEncoding :=
    projectFirst RawShapeCode.bitEncoding Row
  let mate : Program _ _ RawInput Row :=
    projectSecond RawShapeCode.bitEncoding Row
  let attach : Program _ _ RawInput Row :=
    (numericRawShapeFieldProgram 4).comp raw
  let edge : Program _ _ RawInput Row :=
    (numericRawShapeFieldProgram 5).comp raw
  exact numericParityCoverPhysicalRowsProgram.comp
    (attach.fanout (edge.fanout mate))

/-- The parity cover rows program computes the physical rows from the attachment and pairing
    tables. -/
@[simp] theorem numericParityCoverRawRowsProgram_run
    (raw : RawShapeCode) (mate : List ℕ) :
    numericParityCoverRawRowsProgram.run (raw, mate) =
      numericParityCoverPhysicalRowsProgram.run
        (raw.attach, (raw.pairing, mate)) := by
  simp [numericParityCoverRawRowsProgram]
  simp [RawShapeCode.serialise]

/-- The same standard machine on dependent shapes under their
raw-backed decodable encoding. -/
noncomputable def numericParityCoverTypedRowsProgram :
    Program (ShapeCode × List ℕ) (List ℕ × List ℕ)
      TypedInput Tables where
  run input := numericParityCoverRawRowsProgram.run
    (RawShapeCode.ofShapeCode input.1, input.2)
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (fun input : ShapeCode × List ℕ =>
        (RawShapeCode.ofShapeCode input.1, input.2))
      (fun input : ShapeCode × List ℕ =>
        numericParityCoverRawRowsProgram.run
          (RawShapeCode.ofShapeCode input.1, input.2))
      (by intro input; rfl) (by intro input; rfl)
      numericParityCoverRawRowsProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (fun input : ShapeCode × List ℕ =>
        (RawShapeCode.ofShapeCode input.1, input.2))
      (fun input : ShapeCode × List ℕ =>
        numericParityCoverRawRowsProgram.run
          (RawShapeCode.ofShapeCode input.1, input.2))
      (by intro input; rfl) (by intro input; rfl)
      numericParityCoverRawRowsProgram.polytime

/-- The parity cover rows program computes the parity cover rows. -/
@[simp] theorem numericParityCoverTypedRowsProgram_run
    (shape : ShapeCode) (mate : List ℕ) :
    numericParityCoverTypedRowsProgram.run (shape, mate) =
      numericParityCoverPhysicalRowsProgram.run
        ((RawShapeCode.ofShapeCode shape).attach,
          ((RawShapeCode.ofShapeCode shape).pairing, mate)) := by
  simp [numericParityCoverTypedRowsProgram]

end SymPlGH.Bridge
