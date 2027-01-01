module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPaidPair

/-!
# Paid, certified planar source after one selected unary-leaf pass

The numeric CSP and its complete enlarged incidence code have the
same exact bytes as a certified fixed-language planar source. The
program is generic in the source language and in the fixed selected
label, so it can be used for the binary pass and then the unary pass.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuSymmetricBinaryLeafPaidSource.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuSymmetricBinaryLeafPaidSource

/-- Print the explicit enlarged RawCode with a standard TM2 program
at the source's proof-erased pair encoding. -/
noncomputable def caiFuBinarySelectedLeafSourceCodeProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (selectedLabel newLabel : ℕ) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language)
      RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      rawCodeBitEncoding := by
  let numeric := physicalBooleanCSPBaseNumericProgram.comp
    (caiFuBinarySelectedPhysicalPairProgram selectedLabel newLabel)
  let inputMap :
      FixedLanguageRawPlanarIncidenceSource P language →
      RawInstance × RawCode := Subtype.val
  let function :
      FixedLanguageRawPlanarIncidenceSource P language → RawCode :=
    fun input => caiFuMixedSelectedLeafCode
      input.val.1 input.val.2 selectedLabel
  have hinput : ∀ input,
      SourceBits.encode (inputMap input) =
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding
          P language).encode input := by
    intro input
    rfl
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (numeric.run (inputMap input)) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [show numeric.run (inputMap input) =
      (caiFuMixedSelectedLeafCode input.val.1 input.val.2
        selectedLabel).toNumeric from by
        change physicalBooleanCSPBaseNumericProgram.run
          ((caiFuBinarySelectedPhysicalPairProgram
            selectedLabel newLabel).run input.val) = _
        rw [caiFuBinarySelectedPhysicalPairProgram_sourceExact
          P language input selectedLabel newLabel]
        exact caiFuBinarySelectedPhysicalNumeric_exact
          P language input selectedLabel newLabel]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      inputMap function hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      inputMap function hinput houtput numeric.polytime }

/-- The selected leaf source code program computes the selected leaf code. -/
@[simp] theorem caiFuBinarySelectedLeafSourceCodeProgram_run
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (selectedLabel newLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (caiFuBinarySelectedLeafSourceCodeProgram P language
      selectedLabel newLabel).run input =
      caiFuMixedSelectedLeafCode input.val.1 input.val.2
        selectedLabel := rfl

/-- Print the numeric CSP together with its certified physical
RawCode, using only source-paid TM2 programs. -/
noncomputable def caiFuBinarySelectedLeafPairProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (selectedLabel newLabel : ℕ) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language)
      (RawInstance × RawCode)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      SourceBits := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  let numeric :=
    (caiFuBinarySelectedUnaryRawStepProgram
      selectedLabel newLabel).comp
      ((projectFirst RawInstance.complexityBitEncoding
        rawCodeBitEncoding).comp raw)
  let physical := caiFuBinarySelectedLeafSourceCodeProgram
    P language selectedLabel newLabel
  exact numeric.fanout physical

/-- The selected leaf pair program writes the selected rewrite and its leaf code. -/
@[simp] theorem caiFuBinarySelectedLeafPairProgram_run
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (selectedLabel newLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (caiFuBinarySelectedLeafPairProgram P language
      selectedLabel newLabel).run input =
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
          input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          selectedLabel) := by
  change
    (((caiFuBinarySelectedUnaryRawStepProgram
        selectedLabel newLabel).comp
      ((projectFirst RawInstance.complexityBitEncoding
        rawCodeBitEncoding).comp
        ((Program.identity SourceBits).restrictInput
          (predicate := RawPlanarIncidenceValid P language)))).run input,
      (caiFuBinarySelectedLeafSourceCodeProgram P language
        selectedLabel newLabel).run input) = _
  simp only [Program.comp_run,
    caiFuBinarySelectedUnaryRawStepProgram_run,
    projectFirst_run, Program.restrictInput_run,
    Program.identity_run,
    caiFuBinarySelectedLeafSourceCodeProgram_run]

/-- Certify the paid output as a full-incidence planar source.
Target-language well-formedness is the only table-specific premise. -/
noncomputable def caiFuBinarySelectedLeafPlanarSourceProgram
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (selectedLabel newLabel : ℕ)
    (hwell : ∀ input : FixedLanguageRawPlanarIncidenceSource
      P sourceLanguage,
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
        input.val.1).WellFormed targetLanguage.toIndexedArityFamily) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P sourceLanguage)
      (FixedLanguageRawPlanarIncidenceSource P targetLanguage)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P sourceLanguage)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P targetLanguage) := by
  exact (caiFuBinarySelectedLeafPairProgram P sourceLanguage
    selectedLabel newLabel).certifyOutput (by
    intro input
    rw [caiFuBinarySelectedLeafPairProgram_run]
    exact caiFuBinarySelectedLeafCode_valid_of_wellFormed
      P sourceLanguage targetLanguage input
      selectedLabel newLabel (hwell input))

/-- The selected leaf planar source program computes the planar source of each input. -/
@[simp] theorem caiFuBinarySelectedLeafPlanarSourceProgram_run_val
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (selectedLabel newLabel : ℕ)
    (hwell : ∀ input : FixedLanguageRawPlanarIncidenceSource
      P sourceLanguage,
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
        input.val.1).WellFormed targetLanguage.toIndexedArityFamily)
    (input : FixedLanguageRawPlanarIncidenceSource P sourceLanguage) :
    ((caiFuBinarySelectedLeafPlanarSourceProgram P
      sourceLanguage targetLanguage selectedLabel newLabel hwell).run
      input).val =
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
          input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          selectedLabel) := by
  simp [caiFuBinarySelectedLeafPlanarSourceProgram]

end SymPlGH.Bridge
