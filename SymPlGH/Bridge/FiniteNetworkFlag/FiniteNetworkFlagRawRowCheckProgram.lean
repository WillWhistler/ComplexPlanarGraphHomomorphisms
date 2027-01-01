module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawShapeFieldsProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawValidate
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid validity of physical tuple rows

One raw tuple row carries a vertex index and a framed list of labels.
Given the physical arity table and label count, the machine checks
the vertex bound, exact row length and every label bound. Mapping this
checker over the tuple word pays for every row. Shape well-formedness,
closedness and self-loop agreement have separate source checks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawRowCheckProgram := natBitEncoding
abbrev FiniteNetworkFlagRawRowCheckProgram.LN := listBitEncoding N_finiteNetworkFlagRawRowCheckProgram
open FiniteNetworkFlagRawRowCheckProgram
abbrev Row_finiteNetworkFlagRawRowCheckProgram := ℕ × List ℕ
abbrev RowEncoding_finiteNetworkFlagRawRowCheckProgram := prodBitEncoding N_finiteNetworkFlagRawRowCheckProgram LN
abbrev Input_finiteNetworkFlagRawRowCheckProgram := (List ℕ × ℕ) × Row_finiteNetworkFlagRawRowCheckProgram
abbrev FiniteNetworkFlagRawRowCheckProgram.InputEncoding :=
  prodBitEncoding (prodBitEncoding LN N_finiteNetworkFlagRawRowCheckProgram) RowEncoding_finiteNetworkFlagRawRowCheckProgram

/-- The exact Boolean condition checked on one physical row. -/
def finiteNetworkFlagPhysicalRowValid
    (arities : List ℕ) (labelCount : ℕ) (row : Row_finiteNetworkFlagRawRowCheckProgram) : Bool :=
  decide (row.1 < arities.length) &&
    decide (row.2.length = arities[row.1]?.getD 0) &&
    (row.2.map (fun label => decide (label < labelCount))).foldl
      (fun accumulated valid => accumulated && valid) true

/-- Three source-paid finite scans: one arity-table lookup, two
natural comparisons, and the row's label comparisons. -/
noncomputable def finiteNetworkFlagPhysicalRowCheckProgram :
    Program Input_finiteNetworkFlagRawRowCheckProgram Bool InputEncoding boolBitEncoding := by
  let first : Program Input_finiteNetworkFlagRawRowCheckProgram (List ℕ × ℕ)
      InputEncoding (prodBitEncoding LN N_finiteNetworkFlagRawRowCheckProgram) :=
    projectFirst (prodBitEncoding LN N_finiteNetworkFlagRawRowCheckProgram) RowEncoding_finiteNetworkFlagRawRowCheckProgram
  let second : Program Input_finiteNetworkFlagRawRowCheckProgram Row_finiteNetworkFlagRawRowCheckProgram InputEncoding RowEncoding_finiteNetworkFlagRawRowCheckProgram :=
    projectSecond (prodBitEncoding LN N_finiteNetworkFlagRawRowCheckProgram) RowEncoding_finiteNetworkFlagRawRowCheckProgram
  let arities : Program Input_finiteNetworkFlagRawRowCheckProgram (List ℕ) InputEncoding LN :=
    (projectFirst LN N_finiteNetworkFlagRawRowCheckProgram).comp first
  let labelCount : Program Input_finiteNetworkFlagRawRowCheckProgram ℕ InputEncoding N_finiteNetworkFlagRawRowCheckProgram :=
    (projectSecond LN N_finiteNetworkFlagRawRowCheckProgram).comp first
  let vertex : Program Input_finiteNetworkFlagRawRowCheckProgram ℕ InputEncoding N_finiteNetworkFlagRawRowCheckProgram :=
    (projectFirst N_finiteNetworkFlagRawRowCheckProgram LN).comp second
  let labels : Program Input_finiteNetworkFlagRawRowCheckProgram (List ℕ) InputEncoding LN :=
    (projectSecond N_finiteNetworkFlagRawRowCheckProgram LN).comp second
  let arityCount : Program Input_finiteNetworkFlagRawRowCheckProgram ℕ InputEncoding N_finiteNetworkFlagRawRowCheckProgram :=
    (lengthFramedList N_finiteNetworkFlagRawRowCheckProgram).comp arities
  let vertexOK : Program Input_finiteNetworkFlagRawRowCheckProgram Bool InputEncoding boolBitEncoding :=
    lessThan.comp (vertex.fanout arityCount)
  let arityAt : Program Input_finiteNetworkFlagRawRowCheckProgram ℕ InputEncoding N_finiteNetworkFlagRawRowCheckProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawRowCheckProgram 0).comp (vertex.fanout arities)
  let labelRowLength : Program Input_finiteNetworkFlagRawRowCheckProgram ℕ InputEncoding N_finiteNetworkFlagRawRowCheckProgram :=
    (lengthFramedList N_finiteNetworkFlagRawRowCheckProgram).comp labels
  let arityOK : Program Input_finiteNetworkFlagRawRowCheckProgram Bool InputEncoding boolBitEncoding :=
    equal.comp (labelRowLength.fanout arityAt)
  let labelOK : Program Input_finiteNetworkFlagRawRowCheckProgram Bool InputEncoding boolBitEncoding :=
    allBoolFramedListProgram.comp
      ((retainedWordRow
        (lessThan.comp (swapProduct N_finiteNetworkFlagRawRowCheckProgram N_finiteNetworkFlagRawRowCheckProgram))).comp
          (labelCount.fanout labels))
  exact andBoolProgram.comp
    ((andBoolProgram.comp (vertexOK.fanout arityOK)).fanout labelOK)

/-- The row check program checks one physical row against the arities and the label count. -/
@[simp] theorem finiteNetworkFlagPhysicalRowCheckProgram_run
    (arities : List ℕ) (labelCount : ℕ) (row : Row_finiteNetworkFlagRawRowCheckProgram) :
    finiteNetworkFlagPhysicalRowCheckProgram.run
        ((arities, labelCount), row) =
      finiteNetworkFlagPhysicalRowValid arities labelCount row := by
  simp [finiteNetworkFlagPhysicalRowCheckProgram,
    finiteNetworkFlagPhysicalRowValid,
    allBoolFramedListProgram_run,
    retainedWordRow_run]

abbrev FiniteNetworkFlagRawRowCheckProgram.RawTail := List Unit × List Row_finiteNetworkFlagRawRowCheckProgram
abbrev FiniteNetworkFlagRawRowCheckProgram.RawTailEncoding :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding RowEncoding_finiteNetworkFlagRawRowCheckProgram)

/-- Scan all physically framed raw tuple rows against the encoded
shape's arity field and the marker-list label count. -/
noncomputable def finiteNetworkFlagRawRowsCheckProgram :
    Program FiniteNetworkFlagRawInput Bool
      finiteNetworkFlagRawInputEncoding boolBitEncoding := by
  let shape : Program FiniteNetworkFlagRawInput ShapeCode
      finiteNetworkFlagRawInputEncoding
      ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding RawTailEncoding
  let tail : Program FiniteNetworkFlagRawInput RawTail
      finiteNetworkFlagRawInputEncoding RawTailEncoding :=
    projectSecond ShapeCode.rawBackedBitEncoding RawTailEncoding
  let arities : Program FiniteNetworkFlagRawInput (List ℕ)
      finiteNetworkFlagRawInputEncoding LN :=
    (finiteNetworkShapeFieldProgram 6).comp shape
  let markers : Program FiniteNetworkFlagRawInput (List Unit)
      finiteNetworkFlagRawInputEncoding
      (listBitEncoding unitBitEncoding) :=
    (projectFirst (listBitEncoding unitBitEncoding)
      (listBitEncoding RowEncoding_finiteNetworkFlagRawRowCheckProgram)).comp tail
  let labelCount : Program FiniteNetworkFlagRawInput ℕ
      finiteNetworkFlagRawInputEncoding N_finiteNetworkFlagRawRowCheckProgram :=
    (lengthFramedList unitBitEncoding).comp markers
  let rows : Program FiniteNetworkFlagRawInput (List Row_finiteNetworkFlagRawRowCheckProgram)
      finiteNetworkFlagRawInputEncoding
      (listBitEncoding RowEncoding_finiteNetworkFlagRawRowCheckProgram) :=
    (projectSecond (listBitEncoding unitBitEncoding)
      (listBitEncoding RowEncoding_finiteNetworkFlagRawRowCheckProgram)).comp tail
  let checked : Program FiniteNetworkFlagRawInput (List Bool)
      finiteNetworkFlagRawInputEncoding
      (listBitEncoding boolBitEncoding) :=
    (retainedWordRow finiteNetworkFlagPhysicalRowCheckProgram).comp
      ((arities.fanout labelCount).fanout rows)
  exact allBoolFramedListProgram.comp checked

/-- The typed shape's sixth physical field is precisely its ordered
vertex arity list. -/
theorem finiteNetworkShapeFieldProgram_arity
    (code : ShapeCode) :
    (finiteNetworkShapeFieldProgram 6).run code =
      List.ofFn code.arity := by
  simp [finiteNetworkShapeFieldProgram_run,
    RawShapeCode.serialise, RawShapeCode.ofShapeCode]

/-- The rows check program checks all rows. -/
@[simp] theorem finiteNetworkFlagRawRowsCheckProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawRowsCheckProgram.run input =
      ((input.2.2.map fun row =>
        finiteNetworkFlagPhysicalRowValid
          (List.ofFn input.1.arity) input.2.1.length row).foldl
            (fun accumulated valid => accumulated && valid) true) := by
  change ((input.2.2.map fun row =>
      finiteNetworkFlagPhysicalRowCheckProgram.run
        (((finiteNetworkShapeFieldProgram 6).run input.1,
            input.2.1.length), row)).foldl
      (fun accumulated valid => accumulated && valid) true) = _
  simp [RawShapeCode.serialise, RawShapeCode.ofShapeCode]

end SymPlGH.Bridge
