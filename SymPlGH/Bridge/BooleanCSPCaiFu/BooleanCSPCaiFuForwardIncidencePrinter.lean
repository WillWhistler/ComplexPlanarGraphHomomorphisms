module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardIncidenceSource
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRightLabelsProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Source-paid right label printer for forward Cai–Fu incidence

The numeric CSP word stores one label per constraint. The complete
physical incidence word stores the matching right rows. A standard
two-tape program zips these framed lists and replaces only the
right-row signature labels, preserving ordered ports and edge names.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuForwardIncidencePrinter := natBitEncoding
abbrev BooleanCSPCaiFuForwardIncidencePrinter.NL := listBitEncoding N_booleanCSPCaiFuForwardIncidencePrinter
open BooleanCSPCaiFuForwardIncidencePrinter
abbrev BooleanCSPCaiFuForwardIncidencePrinter.RowBits := numericRowBitEncoding
abbrev BooleanCSPCaiFuForwardIncidencePrinter.RowsBits := listBitEncoding RowBits
abbrev NumericInput :=
  prodBitEncoding RawInstance.complexityBitEncoding
    numericCodeBitEncoding

/-- Total numeric printer; malformed source row counts use label zero
outside the numeric constraint list. -/
noncomputable def caiFuForwardIncidenceNumericProgram :
    Program (RawInstance × NumericCode) NumericCode
      NumericInput numericCodeBitEncoding := by
  let source : Program _ RawInstance NumericInput
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding
      numericCodeBitEncoding
  let code : Program _ NumericCode NumericInput
      numericCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding
      numericCodeBitEncoding
  let labels : Program _ (List ℕ) NumericInput NL :=
    (mapFramedList RawConstraint.labelProgram).comp
      (RawInstance.constraintsFrameProgram.comp source)
  let count := numericCountProgram.comp code
  let left := (numericSideProgram false).comp code
  let right := (numericSideProgram true).comp code
  let relabeled : Program _ (List NumericRow) NumericInput RowsBits :=
    (mapFramedList numericTemporaryConstraintCellProgram).comp
      ((zipFramedListsWithDefault RowBits N_booleanCSPCaiFuForwardIncidencePrinter 0).comp
        (right.fanout labels))
  exact count.fanout (left.fanout relabeled)

/-- The numeric forward incidence program relabels each right row by its forward label. -/
@[simp] theorem caiFuForwardIncidenceNumericProgram_run
    (source : RawInstance) (code : NumericCode) :
    caiFuForwardIncidenceNumericProgram.run (source, code) =
      (code.1,
        (code.2.1,
          code.2.2.mapIdx fun index row =>
            (caiFuForwardRightLabel source index, row.2))) := by
  simp [caiFuForwardIncidenceNumericProgram,
    caiFuForwardRightLabel, numericCountProgram,
    numericSideProgram, List.mapIdx_eq_ofFn]
  funext index
  simp [numericTemporaryConstraintCellProgram,
    RawConstraint.labelProgram]

/-- The numeric printer agrees with indexed right relabeling of a
typed physical code, including repeated and empty right rows. -/
theorem caiFuForwardIncidenceNumericProgram_typed
    (source : RawInstance) (code : RawCode) :
    caiFuForwardIncidenceNumericProgram.run
      (source, code.toNumeric) =
        (caiFuIndexedRightRelabel code
          (fun index _ => caiFuForwardRightLabel source index)).toNumeric := by
  rw [caiFuForwardIncidenceNumericProgram_run]
  simp [RawCode.toNumeric, Row.toNumeric,
    caiFuIndexedRightRelabel, List.mapIdx_eq_ofFn,
    List.map_ofFn, Function.comp_def, Row.mapLabel]

/-- The typed raw-code printer has the same standard two-tape
machine as the numeric framed-list construction. -/
noncomputable def caiFuForwardIncidenceRawProgram :
    Program (RawInstance × RawCode) RawCode
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding) rawCodeBitEncoding := by
  let numeric := caiFuForwardIncidenceNumericProgram
  let inputMap : RawInstance × RawCode → RawInstance × NumericCode :=
    fun pair => (pair.1, pair.2.toNumeric)
  let function : RawInstance × RawCode → RawCode :=
    fun pair => caiFuIndexedRightRelabel pair.2
      (fun index _ => caiFuForwardRightLabel pair.1 index)
  have hinput : ∀ pair,
      (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding).encode (inputMap pair) =
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding).encode pair := by
    intro ⟨source, code⟩
    change (prodBitEncoding RawInstance.complexityBitEncoding
      numericCodeBitEncoding).encode (source, code.toNumeric) =
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding).encode (source, code)
    simp only [prodBitEncoding_encode]
    exact congrArg
      (fun bits => productFirstFrame
        (RawInstance.complexityBitEncoding.encode source) ++ bits)
      (rawCode_toNumeric_encode code)
  have houtput : ∀ pair,
      numericCodeBitEncoding.encode (numeric.run (inputMap pair)) =
      rawCodeBitEncoding.encode (function pair) := by
    intro ⟨source, code⟩
    change numericCodeBitEncoding.encode
      (caiFuForwardIncidenceNumericProgram.run
        (source, code.toNumeric)) =
      rawCodeBitEncoding.encode
        (caiFuIndexedRightRelabel code
          (fun index _ => caiFuForwardRightLabel source index))
    rw [caiFuForwardIncidenceNumericProgram_typed]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      inputMap function hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      inputMap function hinput houtput numeric.polytime }

/-- The raw forward incidence program relabels each right row by its forward label. -/
@[simp] theorem caiFuForwardIncidenceRawProgram_run
    (source : RawInstance) (code : RawCode) :
    caiFuForwardIncidenceRawProgram.run (source, code) =
      caiFuIndexedRightRelabel code
        (fun index _ => caiFuForwardRightLabel source index) := rfl

/-- Restrict the paid raw printer to the exact checked physical CSP
source and certify its unrestricted Hadamard-parity output. -/
noncomputable def caiFuForwardIncidenceSourceProgram
    (P : Presentation 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList P.palette.right))
      (CaiFuEQcRawSource
        (P.palette.right.map
          (SymPlGH.Problem.Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)))))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right.map
          (SymPlGH.Problem.Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K))))) := by
  let raw := caiFuForwardIncidenceRawProgram.restrictInput
    (predicate := RawPlanarIncidenceValid P
      (languageOfList P.palette.right))
  exact raw.certifyOutput (by
    intro input
    exact caiFuForwardIncidenceCode_valid P input)

/-- The forward incidence source program computes the forward incidence source of the input. -/
@[simp] theorem caiFuForwardIncidenceSourceProgram_run
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardIncidenceSourceProgram P).run input =
      caiFuForwardIncidenceSource P input := by
  apply Subtype.ext
  rfl

end SymPlGH.Bridge
