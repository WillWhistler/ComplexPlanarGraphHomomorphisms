module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRotationAccepted
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryPhysicalWriter
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion

/-!
# Certified planar mixed virtual unary power target

The source-paid numeric rewrite and physical repeated-leaf RawCode form
an official fixed-language planar CSP incidence source. This includes
the physical variable-rotation checker, complete incidence, exact
right-row arities, and the semantic plane certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuCor76MixedVirtualPowerPlanarSource.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76MixedVirtualPowerPlanarSource

/-- All conditions of the official encoded planar source hold for the
literal mixed repeated-leaf output. -/
theorem caiFuCor76MixedPowerLeafCode_valid
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    RawPlanarIncidenceValid P (caiFuCor76MixedLanguage P table)
      (caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length right.label.val input.val.1,
        caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2) := by
  let target := caiFuCor76MixedPowerLeafCode
    P.palette.right.length input.val.1 input.val.2
  have hzero := caiFuCor76MixedPowerLeafCode_sourceZeroLabels
    P table ω input
  have hinc := caiFuCor76MixedPowerLeafCode_sourceIncidence
    P table ω input
  exact rawPlanarIncidenceValid_of_rightMajor P
    (caiFuCor76MixedLanguage P table)
    (caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length right.label.val input.val.1)
    (caiFuCor76MixedVirtualPowerRewrite_wellFormed
      P table ω right input.val.1 input.property.wellFormed)
    target hinc.1 hinc.2 hzero.1 hzero.2
    (caiFuCor76MixedPowerLeafCode_sourceRightMajor P table ω input)
    (caiFuCor76MixedPowerLeafCode_sourceRightPortLengths
      P table ω right.label.val input)
    (caiFuCor76MixedPowerLeafCode_rotationAccepted
      P table ω right.label.val input)
    (caiFuCor76MixedPowerLeafCode_sourceIsPlane P table ω input)

private theorem splitLengths_flatten_map_length_mixedPower
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- The paid physical pair printer has exactly the numeric RawCode
shape of the typed mixed repeated-leaf incidence code. -/
theorem caiFuCor76MixedPowerPhysicalNumericProgram_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    physicalBooleanCSPBaseNumericProgram.run
      ((caiFuCor76MixedPowerPhysicalPairProgram
        P.palette.right.length right.label.val).run input.val) =
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).toNumeric := by
  let target := caiFuCor76MixedPowerLeafCode
    P.palette.right.length input.val.1 input.val.2
  let printed := caiFuCor76MixedVirtualPowerRewrite
    P.palette.right.length right.label.val input.val.1
  let leftRows := target.left.map
    (fun row => row.ports.map Fin.val)
  let rightRows := target.right.map
    (fun row => row.ports.map Fin.val)
  have hmajor := caiFuCor76MixedPowerLeafCode_sourceRightMajor
    P table ω input
  change (sidePorts target.right).map Fin.val =
    List.range target.edgeCount at hmajor
  have hflat : rightRows.flatten = List.range target.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have harities := caiFuCor76MixedPowerLeafCode_sourceRightPortLengths
    P table ω right.label.val input
  change target.right.map (fun row => row.ports.length) =
    printed.constraints.map (fun item => item.scope.length) at harities
  have hcount : printed.scopeEntryCount = target.edgeCount := by
    rw [RawInstance.scopeEntryCount, ← harities]
    calc
      _ = (rightRows.map List.length).sum := by
        simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows.flatten.length := by simp
      _ = target.edgeCount := by rw [hflat]; simp
  have hsplit :
      (printed.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range printed.scopeEntryCount) = rightRows := by
    calc
      _ = (rightRows.map List.length).splitLengths
          rightRows.flatten := by
            rw [hcount, ← hflat, ← harities]
            simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows :=
        splitLengths_flatten_map_length_mixedPower rightRows
  have hzero := caiFuCor76MixedPowerLeafCode_sourceZeroLabels
    P table ω input
  have hleftNumeric : target.left.map Row.toNumeric =
      leftRows.map (fun ports => (0, ports)) := by
    simp only [leftRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzero.1 row hrow]
  have hrightNumeric : target.right.map Row.toNumeric =
      rightRows.map (fun ports => (0, ports)) := by
    simp only [rightRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzero.2 row hrow]
  rw [caiFuCor76MixedPowerPhysicalPairProgram_sourceExact
    P table ω right.label.val input,
    physicalBooleanCSPBaseNumericProgram_run]
  change (printed.scopeEntryCount,
      (leftRows.map (fun ports => (0, ports)),
        ((printed.constraints.map (fun item => item.scope.length)).splitLengths
          (List.range printed.scopeEntryCount)).map
            (fun ports => (0, ports)))) = target.toNumeric
  rw [hsplit, hcount]
  change (target.edgeCount,
      (leftRows.map (fun ports => (0, ports)),
        rightRows.map (fun ports => (0, ports)))) =
    (target.edgeCount,
      (target.left.map Row.toNumeric,
        target.right.map Row.toNumeric))
  rw [hleftNumeric, hrightNumeric]

/-- A typed, source-paid standard-TM2 program prints the literal
planar mixed repeated-leaf RawCode. -/
noncomputable def caiFuCor76MixedPowerLeafSourceCodeProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right))
      RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right))
      rawCodeBitEncoding := by
  let numeric := physicalBooleanCSPBaseNumericProgram.comp
    (caiFuCor76MixedPowerPhysicalPairProgram
      P.palette.right.length right.label.val)
  let inputMap :
      FixedLanguageRawPlanarIncidenceSource P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right) →
      RawInstance × RawCode := Subtype.val
  let function :
      FixedLanguageRawPlanarIncidenceSource P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right) →
      RawCode := fun input =>
        caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2
  have hinput : ∀ input,
      SourceBits.encode (inputMap input) =
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (languageOfList
            (caiFuCor76MixedVirtualPresentation P table ω
              ).palette.right)).encode input := by
    intro input
    rfl
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (numeric.run (inputMap input)) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [show numeric.run (inputMap input) =
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).toNumeric from by
        exact caiFuCor76MixedPowerPhysicalNumericProgram_exact
          P table ω right input]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      inputMap function hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      inputMap function hinput houtput numeric.polytime }

/-- The leaf source code program computes the mixed power leaf code. -/
@[simp] theorem caiFuCor76MixedPowerLeafSourceCodeProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedPowerLeafSourceCodeProgram
      P table ω right).run input =
      caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2 := rfl

end SymPlGH.Bridge
