module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcRawSource
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# One standard-TM2 printer for unrestricted even-parity row labels

The source's left rows have arbitrary physical degree. This machine
counts each framed port list and replaces only that row's label by the
count, retaining the complete port sequence, right rows, and edge
count. The output remains a raw code, so the machine type does not
vary with the input's degree bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuUniformEQcLabelPrinter := natBitEncoding
abbrev BooleanCSPCaiFuUniformEQcLabelPrinter.NL := listBitEncoding N_booleanCSPCaiFuUniformEQcLabelPrinter
open BooleanCSPCaiFuUniformEQcLabelPrinter
abbrev BooleanCSPCaiFuUniformEQcLabelPrinter.NR := numericRowBitEncoding

/-- Physical numeric specification of the left row relabeler. -/
def caiFuNumericRowArityLabel (row : NumericRow) : NumericRow :=
  (row.2.length, row.2)

/-- The numeric code with every left row relabelled by its arity. -/
def caiFuNumericCodeLeftArityLabels (code : NumericCode) : NumericCode :=
  (code.1,
    (code.2.1.map caiFuNumericRowArityLabel, code.2.2))

/-- Count one row's framed ports and retain those same ports. -/
noncomputable def caiFuNumericRowArityLabelProgram :
    Program NumericRow NumericRow NR NR := by
  let ports : Program NumericRow (List ℕ) NR NL :=
    projectSecond N_booleanCSPCaiFuUniformEQcLabelPrinter NL
  exact ((lengthFramedList N_booleanCSPCaiFuUniformEQcLabelPrinter).comp ports).fanout ports

/-- The arity label program labels a row by its arity. -/
@[simp] theorem caiFuNumericRowArityLabelProgram_run
    (row : NumericRow) :
    caiFuNumericRowArityLabelProgram.run row =
      caiFuNumericRowArityLabel row := rfl

/-- Map the row printer across the entire left side while copying
both the right side and the edge count. -/
noncomputable def caiFuNumericCodeLeftArityLabelsProgram :
    Program NumericCode NumericCode
      numericCodeBitEncoding numericCodeBitEncoding := by
  let count := numericCountProgram
  let left := (mapFramedList caiFuNumericRowArityLabelProgram).comp
    (numericSideProgram false)
  let right := numericSideProgram true
  exact (count.fanout (left.fanout right)).transport
    caiFuNumericCodeLeftArityLabels (by
      intro code
      simp [count, left, right,
        caiFuNumericCodeLeftArityLabels,
        caiFuNumericRowArityLabelProgram,
        mapFramedList_run, numericCountProgram,
        numericSideProgram, caiFuNumericRowArityLabel])

/-- The left arity labels program labels each left row by its arity. -/
@[simp] theorem caiFuNumericCodeLeftArityLabelsProgram_run
    (code : NumericCode) :
    caiFuNumericCodeLeftArityLabelsProgram.run code =
      caiFuNumericCodeLeftArityLabels code := rfl

/-- Erasing edge-bound proofs before or after left arity relabeling
produces the same numeric code. -/
theorem caiFuLeftArityRelabel_toNumeric
    (code : RawCode) :
    (caiFuLeftArityRelabel code).toNumeric =
      caiFuNumericCodeLeftArityLabels code.toNumeric := by
  simp [caiFuLeftArityRelabel, RawCode.mapRowLabels,
    RawCode.toNumeric, Row.toNumeric, Row.mapLabel,
    caiFuNumericCodeLeftArityLabels,
    caiFuNumericRowArityLabel, List.map_map,
    Function.comp_def]

/-- The output raw-code word is exactly the numeric program's word;
all `Fin` edge-bound proofs are erased. -/
theorem caiFuLeftArityRelabel_numeric_encode
    (code : RawCode) :
    rawCodeBitEncoding.encode (caiFuLeftArityRelabel code) =
      numericCodeBitEncoding.encode
        (caiFuNumericCodeLeftArityLabelsProgram.run code.toNumeric) := by
  rw [caiFuNumericCodeLeftArityLabelsProgram_run,
    ← caiFuLeftArityRelabel_toNumeric,
    rawCode_toNumeric_encode]

/-- One uniform standard two-tape program relabels arbitrary-degree
left rows, with time and output size polynomial in the raw codeword. -/
noncomputable def caiFuLeftArityRelabelProgram :
    Program RawCode RawCode rawCodeBitEncoding rawCodeBitEncoding := by
  let numeric := caiFuNumericCodeLeftArityLabelsProgram
  exact Program.ofPolytime
    rawCodeBitEncoding rawCodeBitEncoding
    caiFuLeftArityRelabel
    (PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := numeric.run)
      (function := caiFuLeftArityRelabel)
      (fun code => rawCode_toNumeric_encode code)
      (fun code => (caiFuLeftArityRelabel_numeric_encode code).symm)
      numeric.polytime)

/-- The left arity relabel program labels each left row by its arity. -/
@[simp] theorem caiFuLeftArityRelabelProgram_run
    (code : RawCode) :
    caiFuLeftArityRelabelProgram.run code =
      caiFuLeftArityRelabel code := by
  simp [caiFuLeftArityRelabelProgram]

/-- Restricting the uniform printer to the fixed unrestricted source
retains its standard-TM2 certificate. -/
noncomputable def caiFuEQcRawSourceLabelPrinter
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :
    Program (CaiFuEQcRawSource right) RawCode
      (caiFuEQcRawSourceBitEncoding right)
      rawCodeBitEncoding :=
  caiFuLeftArityRelabelProgram.restrictInput
    (predicate := CaiFuEQcRawCodeValid right)

/-- The label printer computes the labelled raw source. -/
@[simp] theorem caiFuEQcRawSourceLabelPrinter_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    (caiFuEQcRawSourceLabelPrinter right).run input =
      caiFuLeftArityRelabel input.val := by
  exact (Program.restrictInput_run
    caiFuLeftArityRelabelProgram input).trans
      (caiFuLeftArityRelabelProgram_run input.val)

end SymPlGH.Bridge
