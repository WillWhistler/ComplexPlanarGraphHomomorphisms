module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeLabelBoundProgram
public import SymPlGH.Diagram.RawGlueMachineFields
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Finite

/-!
# Costed raw vertex-port row sizes and ranges

This checks the numeric first-stage vertex-table clauses: one arity and one
port row per vertex, the length of each port row equals its declared arity,
and every listed port flag is below the declared flag count. It does not
check attachments, distinctness, or global flag coverage.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodeRawPortSizeProgram.N := natBitEncoding
open MixedNumericPhysicalCodeRawPortSizeProgram
abbrev MixedNumericPhysicalCodeRawPortSizeProgram.B := boolBitEncoding
abbrev MixedNumericPhysicalCodeRawPortSizeProgram.Row := listBitEncoding natBitEncoding
abbrev MixedNumericPhysicalCodeRawPortSizeProgram.Rows := listBitEncoding Row
abbrev MixedNumericPhysicalCodeRawPortSizeProgram.Block := prodBitEncoding N Row
abbrev CountBlock := prodBitEncoding N Block

/-- Finite Boolean conjunction used by the row validators. -/
noncomputable def numericRawBoolAndProgram :
    Program (Bool × Bool) Bool
      (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun flags => flags.1 && flags.2)

/-- The conjunction program computes the Boolean conjunction. -/
@[simp] theorem numericRawBoolAndProgram_run (left right : Bool) :
    numericRawBoolAndProgram.run (left, right) =
      (left && right) := rfl

/-- One dynamic bound is retained while every framed numeric row entry is
compared against it by the canonical binary comparison TM2. -/
noncomputable def numericRawBoundedRowProgram :
    Program (ℕ × List ℕ) Bool
      (prodBitEncoding N Row) B := by
  let less : Program (ℕ × ℕ) Bool
      (prodBitEncoding N N) B :=
    lessThan.comp (swapProduct N N)
  exact allTrueFramedListProgram.comp (retainedWordRow less)

/-- The bounded row check tests that all entries are below the bound. -/
@[simp] theorem numericRawBoundedRowProgram_run
    (bound : ℕ) (row : List ℕ) :
    numericRawBoundedRowProgram.run (bound, row) =
      decide (∀ entry ∈ row, entry < bound) := by
  change allTrueFramedListProgram.run
    (row.map fun entry => decide (entry < bound)) = _
  rw [allTrueFramedListProgram_run]
  simp

/-- One vertex's declared arity agrees with the physical port-row length,
and every flag in that row is in range. -/
noncomputable def numericRawPortBlockProgram :
    Program (ℕ × (ℕ × List ℕ)) Bool CountBlock B := by
  let flag_count : Program _ _ CountBlock N :=
    projectFirst N Block
  let block : Program _ _ CountBlock Block :=
    projectSecond N Block
  let arity : Program _ _ CountBlock N :=
    (projectFirst N Row).comp block
  let row : Program _ _ CountBlock Row :=
    (projectSecond N Row).comp block
  let length := (lengthFramedList N).comp row
  let rightLength := equal.comp (length.fanout arity)
  let rightRange := numericRawBoundedRowProgram.comp
    (flag_count.fanout row)
  exact numericRawBoolAndProgram.comp
    (rightLength.fanout rightRange)

/-- The port block check tests the length and the bounds of a port row. -/
@[simp] theorem numericRawPortBlockProgram_run
    (flag_count arity : ℕ) (row : List ℕ) :
    numericRawPortBlockProgram.run
      (flag_count, (arity, row)) =
      decide (row.length = arity ∧
        ∀ flag ∈ row, flag < flag_count) := by
  simp [numericRawPortBlockProgram]

/-- An unchecked raw shape has an arity and a port row at every declared
vertex, with matching row lengths and in-range port flags. -/
abbrev RawNumericPhysicalPortRowsSized
    (raw : RawShapeCode) : Prop :=
  raw.arity.length = raw.vertexCount ∧
  raw.portFlag.length = raw.vertexCount ∧
  ∀ block ∈ raw.arity.mapIdx
      (fun index arity =>
        (arity, raw.portFlag[index]?.getD [])),
    block.2.length = block.1 ∧
      ∀ flag ∈ block.2, flag < raw.flag_count

/-- The physical raw arity row is fixed field six. -/
noncomputable def rawNumericPhysicalArityTableProgram :
    Program RawShapeCode (List ℕ)
      RawShapeCode.bitEncoding Row :=
  RawShapeCode.fixedNaturalRowProgram 6

/-- The arity table program returns the arities. -/
@[simp] theorem rawNumericPhysicalArityTableProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalArityTableProgram.run raw = raw.arity :=
  RawShapeCode.fixedNaturalRowProgram_six raw

/-- The physical port-row list begins after the eight fixed raw fields. -/
noncomputable def rawNumericPhysicalPortTableProgram :
    Program RawShapeCode (List (List ℕ))
      RawShapeCode.bitEncoding Rows :=
  RawShapeCode.naturalPortRowsProgram

/-- The port table program computes the port flags of the raw shape. -/
@[simp] theorem rawNumericPhysicalPortTableProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPortTableProgram.run raw = raw.portFlag :=
  RawShapeCode.naturalPortRowsProgram_run raw

/-- Map the local block checker over arity/port rows with the declared
flag count retained. A separate length check below rules out defaults. -/
noncomputable def rawNumericPhysicalPortBlocksProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let flag_count := RawShapeCode.scalarNaturalProgram 0
  let pairs := (zipFramedListsWithDefault N Row []).comp
    (rawNumericPhysicalArityTableProgram.fanout
      rawNumericPhysicalPortTableProgram)
  let checks := (retainedWordRow numericRawPortBlockProgram).comp
    (flag_count.fanout pairs)
  exact allTrueFramedListProgram.comp checks

/-- The port blocks check tests all port rows. -/
@[simp] theorem rawNumericPhysicalPortBlocksProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPortBlocksProgram.run raw =
      decide (∀ block ∈ raw.arity.mapIdx
        (fun index arity =>
          (arity, raw.portFlag[index]?.getD [])),
        block.2.length = block.1 ∧
          ∀ flag ∈ block.2, flag < raw.flag_count) := by
  have hcount := RawShapeCode.scalarNaturalProgram_zero raw
  have harity := rawNumericPhysicalArityTableProgram_run raw
  have hports := rawNumericPhysicalPortTableProgram_run raw
  change allTrueFramedListProgram.run
    ((retainedWordRow numericRawPortBlockProgram).run
      ((RawShapeCode.scalarNaturalProgram 0).run raw,
        (zipFramedListsWithDefault N Row []).run
          (rawNumericPhysicalArityTableProgram.run raw,
            rawNumericPhysicalPortTableProgram.run raw))) = _
  rw [retainedWordRow_run, hcount, harity, hports,
    zipFramedListsWithDefault_run,
    allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  have hblock (block : ℕ × List ℕ) :
      (numericRawPortBlockProgram.run
        (raw.flag_count, block) = true) ↔
      block.2.length = block.1 ∧
        ∀ flag ∈ block.2, flag < raw.flag_count := by
    rcases block with ⟨arity, row⟩
    simp
  simp [Function.comp_def, hblock,
    List.forall_iff_forall_mem]

/-- The two vertex-table lengths each equal the declared vertex count. -/
noncomputable def rawNumericPhysicalVertexTableCountsProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let vertexCount := RawShapeCode.scalarNaturalProgram 1
  let arityLength := (lengthFramedList N).comp
    rawNumericPhysicalArityTableProgram
  let portLength := (lengthFramedList Row).comp
    rawNumericPhysicalPortTableProgram
  let arityOK := equal.comp (arityLength.fanout vertexCount)
  let portsOK := equal.comp (portLength.fanout vertexCount)
  exact numericRawBoolAndProgram.comp
    (arityOK.fanout portsOK)

/-- The table counts check tests that the vertex tables have one entry per vertex. -/
@[simp] theorem rawNumericPhysicalVertexTableCountsProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalVertexTableCountsProgram.run raw =
      decide (raw.arity.length = raw.vertexCount ∧
        raw.portFlag.length = raw.vertexCount) := by
  change ((decide ((rawNumericPhysicalArityTableProgram.run raw).length =
      (RawShapeCode.scalarNaturalProgram 1).run raw)) &&
    (decide ((rawNumericPhysicalPortTableProgram.run raw).length =
      (RawShapeCode.scalarNaturalProgram 1).run raw))) = _
  rw [rawNumericPhysicalArityTableProgram_run,
    rawNumericPhysicalPortTableProgram_run,
    RawShapeCode.scalarNaturalProgram_one]
  simp

/-- First-stage numeric vertex-table checker over the exact raw shape
encoding. It has a finite TM2 and polynomial output/running-time witnesses. -/
noncomputable def rawNumericPhysicalPortRowsSizeProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B :=
  numericRawBoolAndProgram.comp
    (rawNumericPhysicalVertexTableCountsProgram.fanout
      rawNumericPhysicalPortBlocksProgram)

/-- The port rows size check decides whether the port rows are sized correctly. -/
@[simp] theorem rawNumericPhysicalPortRowsSizeProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPortRowsSizeProgram.run raw =
      decide (RawNumericPhysicalPortRowsSized raw) := by
  simp [rawNumericPhysicalPortRowsSizeProgram,
    RawNumericPhysicalPortRowsSized, Bool.and_assoc]

/-- The checked raw first-stage table certificate supplies exactly the
vertex count, local arity-length, and flag-range conditions scanned above. -/
theorem rawNumericPhysicalPortRowsSized_of_tablesWellSized
    (raw : RawShapeCode) (hsize : raw.TablesWellSized) :
    RawNumericPhysicalPortRowsSized raw := by
  refine ⟨hsize.vertexTables.1, hsize.vertexTables.2, ?_⟩
  have hlength : raw.arity.length = raw.portFlag.length :=
    hsize.vertexTables.1.trans hsize.vertexTables.2.symm
  have hzip :
      raw.arity.mapIdx (fun index arity =>
        (arity, raw.portFlag[index]?.getD [])) =
      raw.arity.zip raw.portFlag := by
    exact (zipFramedListsWithDefault_eq_zip_of_length_eq
      N Row [] raw.arity raw.portFlag hlength)
  rw [hzip]
  exact hsize.portRows

/-- The standard raw-backed numeric encoding carries the exact raw port
table check without inspecting or changing the vertex-label words. -/
noncomputable def mixedNumericPhysicalCodeRawPortRowsSizeProgram :
    Program (LabelledCode (fun _ => ℕ)) Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) B where
  run code := decide (RawNumericPhysicalPortRowsSized
    (RawShapeCode.ofShapeCode code.shape))
  outputSize := by
    let raw := rawNumericPhysicalPortRowsSizeProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalPortRowsSized
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.outputSize)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalPortRowsSizeProgram_run
          (RawShapeCode.ofShapeCode code.shape))
  polytime := by
    let raw := rawNumericPhysicalPortRowsSizeProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolytimeComputable.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalPortRowsSized
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.polytime)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalPortRowsSizeProgram_run
          (RawShapeCode.ofShapeCode code.shape))

/-- The code port rows size check decides whether the port rows of the code are sized correctly. -/
@[simp] theorem mixedNumericPhysicalCodeRawPortRowsSizeProgram_run
    (code : LabelledCode (fun _ => ℕ)) :
    mixedNumericPhysicalCodeRawPortRowsSizeProgram.run code =
      decide (RawNumericPhysicalPortRowsSized
        (RawShapeCode.ofShapeCode code.shape)) := rfl

end SymPlGH.Bridge
