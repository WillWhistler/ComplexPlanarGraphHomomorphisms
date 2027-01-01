module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedPhysicalPairProgram

/-!
# Source-paid explicit selected-leaf RawCode

The paid physical pair printer and the typed planar RawCode have
identical numeric serialization. Transport across the proof-erased
encoding yields one standard-TM2 program for the literal RawCode.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuMixedSelectedSourceCodeProgram.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuMixedSelectedSourceCodeProgram

/-- Print the certified selected-leaf incidence RawCode with one
standard-TM2 source program. The numeric replacement labels are
fixed parameters; they determine the paid physical right-row arities. -/
noncomputable def caiFuMixedSelectedLeafSourceCodeProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      rawCodeBitEncoding := by
  let numeric := physicalBooleanCSPBaseNumericProgram.comp
    (caiFuMixedSelectedPhysicalPairProgram P.palette.right.length
      replacementLabel unaryLabels)
  let inputMap :
      FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table) →
      RawInstance × RawCode := Subtype.val
  let function :
      FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table) → RawCode :=
    fun input => caiFuMixedSelectedLeafCode
      input.val.1 input.val.2 P.palette.right.length
  have hinput : ∀ input,
      SourceBits.encode (inputMap input) =
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuCor76MixedLanguage P table)).encode input := by
    intro input
    rfl
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (numeric.run (inputMap input)) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [show numeric.run (inputMap input) =
      (caiFuMixedSelectedLeafCode input.val.1 input.val.2
        P.palette.right.length).toNumeric from by
        exact caiFuMixedSelectedPhysicalNumericProgram_exact
          P table input replacementLabel unaryLabels]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      inputMap function hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      inputMap function hinput houtput numeric.polytime }

/-- The selected leaf source code program computes the leaf source code. -/
@[simp] theorem caiFuMixedSelectedLeafSourceCodeProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedSelectedLeafSourceCodeProgram P table
      replacementLabel unaryLabels).run input =
      caiFuMixedSelectedLeafCode input.val.1 input.val.2
        P.palette.right.length := rfl

end SymPlGH.Bridge
