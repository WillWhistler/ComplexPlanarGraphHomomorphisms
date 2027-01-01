module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformRightDoubleSplit
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Paid ordered two-corolla source split

The machine reads one fixed appended doubled signature label. It
physically cuts each occurrence's port word at the fixed old arity,
emits two consecutive original-label rows, and copies every other
row, edge count, and left row. No loop bound depends on a proof-only
EQᶜ degree truncation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuUniformRightDoubleSplitProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuUniformRightDoubleSplitProgram := listBitEncoding N_booleanCSPCaiFuUniformRightDoubleSplitProgram
abbrev BooleanCSPCaiFuUniformRightDoubleSplitProgram.NR := numericRowBitEncoding
open BooleanCSPCaiFuUniformRightDoubleSplitProgram
abbrev LNR := listBitEncoding NR

/-- Numeric specification of one local doubled row split. -/
def caiFuNumericRightDoubleSplitRow
    (oldLabel newLabel cut : ℕ) (row : NumericRow) :
    List NumericRow :=
  if row.1 = oldLabel then
    [(newLabel, row.2.take cut), (newLabel, row.2.drop cut)]
  else [row]

/-- The numeric code with each right row of the old label split into two corollas at the cut. -/
def caiFuNumericRightDoubleSplitCode
    (oldLabel newLabel cut : ℕ) (code : NumericCode) :
    NumericCode :=
  (code.1,
    (code.2.1,
      code.2.2.flatMap
        (caiFuNumericRightDoubleSplitRow oldLabel newLabel cut)))

/-- A fixed label comparison, one framed split, and a two-row
conditional print the exact local numeric output. -/
noncomputable def caiFuNumericRightDoubleSplitRowProgram
    (oldLabel newLabel cut : ℕ) :
    Program NumericRow (List NumericRow) NR LNR := by
  let sourceLabel : Program NumericRow ℕ NR N_booleanCSPCaiFuUniformRightDoubleSplitProgram := projectFirst N_booleanCSPCaiFuUniformRightDoubleSplitProgram LN_booleanCSPCaiFuUniformRightDoubleSplitProgram
  let ports : Program NumericRow (List ℕ) NR LN_booleanCSPCaiFuUniformRightDoubleSplitProgram := projectSecond N_booleanCSPCaiFuUniformRightDoubleSplitProgram LN_booleanCSPCaiFuUniformRightDoubleSplitProgram
  let split := (splitAtFramedList N_booleanCSPCaiFuUniformRightDoubleSplitProgram).comp
    ((constant NR N_booleanCSPCaiFuUniformRightDoubleSplitProgram cut).fanout ports)
  let firstPorts := (projectFirst LN_booleanCSPCaiFuUniformRightDoubleSplitProgram LN_booleanCSPCaiFuUniformRightDoubleSplitProgram).comp split
  let secondPorts := (projectSecond LN_booleanCSPCaiFuUniformRightDoubleSplitProgram LN_booleanCSPCaiFuUniformRightDoubleSplitProgram).comp split
  let first := (constant NR N_booleanCSPCaiFuUniformRightDoubleSplitProgram newLabel).fanout firstPorts
  let second := (constant NR N_booleanCSPCaiFuUniformRightDoubleSplitProgram newLabel).fanout secondPorts
  let doubled := (appendFramedList NR).comp
    (((singletonFramedList NR).comp first).fanout
      ((singletonFramedList NR).comp second))
  let old := singletonFramedList NR
  let selected := equal.comp
    (sourceLabel.fanout (constant NR N_booleanCSPCaiFuUniformRightDoubleSplitProgram oldLabel))
  exact ((selectByBool LNR).comp
    (selected.fanout (doubled.fanout old))).transport
    (caiFuNumericRightDoubleSplitRow oldLabel newLabel cut) (by
      intro row
      by_cases h : row.1 = oldLabel <;>
        simp [selected, doubled, first, second, firstPorts,
          secondPorts, split, ports, sourceLabel, old,
          caiFuNumericRightDoubleSplitRow, h])

/-- The row split program splits a doubled numeric row. -/
@[simp] theorem caiFuNumericRightDoubleSplitRowProgram_run
    (oldLabel newLabel cut : ℕ) (row : NumericRow) :
    (caiFuNumericRightDoubleSplitRowProgram
      oldLabel newLabel cut).run row =
      caiFuNumericRightDoubleSplitRow oldLabel newLabel cut row := rfl

/-- The complete fixed-label numeric code rewrite is a standard-TM2
program; every output entry is printed from a physical source row. -/
noncomputable def caiFuNumericRightDoubleSplitCodeProgram
    (oldLabel newLabel cut : ℕ) :
    Program NumericCode NumericCode
      numericCodeBitEncoding numericCodeBitEncoding := by
  let right := (flattenFramedList NR).comp
    ((mapFramedList
      (caiFuNumericRightDoubleSplitRowProgram oldLabel newLabel cut)).comp
      (numericSideProgram true))
  let fields := numericCountProgram.fanout
    ((numericSideProgram false).fanout right)
  exact fields.transport
    (caiFuNumericRightDoubleSplitCode oldLabel newLabel cut) (by
      intro code
      simp [fields, right, caiFuNumericRightDoubleSplitCode,
        mapFramedList_run, flattenFramedList_run,
        numericCountProgram, numericSideProgram, List.flatMap_def]
      congr 1)

/-- The code split program splits the doubled numeric rows. -/
@[simp] theorem caiFuNumericRightDoubleSplitCodeProgram_run
    (oldLabel newLabel cut : ℕ) (code : NumericCode) :
    (caiFuNumericRightDoubleSplitCodeProgram
      oldLabel newLabel cut).run code =
      caiFuNumericRightDoubleSplitCode oldLabel newLabel cut code := rfl

private theorem caiFuRightDoubleSplitRow_toNumeric {edgeCount : ℕ}
    {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (row : Row edgeCount) :
    (caiFuRightDoubleSplitRow right label row).map Row.toNumeric =
      caiFuNumericRightDoubleSplitRow right.length label.val
        (right.get label).arity row.toNumeric := by
  by_cases marked : row.label = right.length
  · simp [caiFuRightDoubleSplitRow, caiFuNumericRightDoubleSplitRow,
      marked, Row.toNumeric, List.map_take, List.map_drop]
  · simp [caiFuRightDoubleSplitRow, caiFuNumericRightDoubleSplitRow,
      marked, Row.toNumeric]

/-- Numeric erasure commutes with the physical split. -/
theorem caiFuRightDoubleSplitCode_toNumeric
    {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode) :
    (caiFuRightDoubleSplitCode right label code).toNumeric =
      caiFuNumericRightDoubleSplitCode right.length label.val
        (right.get label).arity code.toNumeric := by
  simp [caiFuRightDoubleSplitCode, RawCode.toNumeric,
    caiFuNumericRightDoubleSplitCode, List.map_flatMap,
    List.flatMap_map,
    caiFuRightDoubleSplitRow_toNumeric]

/-- The proof-bearing raw split has exactly the costed numeric word.
The only unsupplied theorem for the uniform source conversion is its
planarity certificate, which carries no bytes. -/
noncomputable def caiFuRightDoubleSplitProgram
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) :
    Program RawCode RawCode rawCodeBitEncoding rawCodeBitEncoding := by
  let numeric := caiFuNumericRightDoubleSplitCodeProgram
    right.length label.val (right.get label).arity
  let output := caiFuRightDoubleSplitCode right label
  have houtput (code : RawCode) :
      numericCodeBitEncoding.encode (numeric.run code.toNumeric) =
        rawCodeBitEncoding.encode (output code) := by
    rw [caiFuNumericRightDoubleSplitCodeProgram_run,
      ← caiFuRightDoubleSplitCode_toNumeric right label code,
      rawCode_toNumeric_encode]
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      RawCode.toNumeric output rawCode_toNumeric_encode houtput
      numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      RawCode.toNumeric output rawCode_toNumeric_encode houtput
      numeric.polytime }

/-- The split program computes the split code. -/
@[simp] theorem caiFuRightDoubleSplitProgram_run
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode) :
    (caiFuRightDoubleSplitProgram right label).run code =
      caiFuRightDoubleSplitCode right label code := rfl

/-- Paid unrestricted-source view of the row split. Its output is a
raw code, leaving the planar proof to the geometric vertex-split
theorem. This is exactly the writer needed by that proof. -/
noncomputable def caiFuRightDoubleRawSourceProgram
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) :
    Program
      (CaiFuEQcRawSource
        (right ++ [caiFuRightDoubleSignature (right.get label)]))
      RawCode
      (caiFuEQcRawSourceBitEncoding
        (right ++ [caiFuRightDoubleSignature (right.get label)]))
      rawCodeBitEncoding :=
  (caiFuRightDoubleSplitProgram right label).restrictInput
    (predicate := CaiFuEQcRawCodeValid
      (right ++ [caiFuRightDoubleSignature (right.get label)]))

/-- The raw source program computes the split code of the input. -/
@[simp] theorem caiFuRightDoubleRawSourceProgram_run
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (input : CaiFuEQcRawSource
      (right ++ [caiFuRightDoubleSignature (right.get label)])) :
    (caiFuRightDoubleRawSourceProgram right label).run input =
      caiFuRightDoubleSplitCode right label input.val := by
  exact (Program.restrictInput_run
    (caiFuRightDoubleSplitProgram right label) input).trans
      (caiFuRightDoubleSplitProgram_run right label input.val)

/-- The physical TM2 output has exactly the source value at the raw
coefficient-sum level; the parity bound never enters the machine. -/
theorem caiFuRightDoubleRawSourceProgram_value
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (input : CaiFuEQcRawSource
      (right ++ [caiFuRightDoubleSignature (right.get label)])) :
    caiFuEQcRawCodeValue right
        ((caiFuRightDoubleRawSourceProgram right label).run input) =
      caiFuEQcRawValue
        (right ++ [caiFuRightDoubleSignature (right.get label)])
        input := by
  rw [caiFuRightDoubleRawSourceProgram_run]
  exact caiFuRightDoubleSplitCode_value right label input.val
    input.property.rightValid

end SymPlGH.Bridge
