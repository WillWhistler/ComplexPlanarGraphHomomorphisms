module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRowsExact
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalWriter

/-!
# Encoded physical writer for source-paid fourth-root unary powers

The standard-TM2 printer's numeric result agrees with the numeric
view of the explicit repeated-leaf incidence code. This statement is
independent of the separate plane certificate for that code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuCor76OneUnaryPhysicalWriter.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76OneUnaryPhysicalWriter

private theorem splitLengths_flatten_map_length_oneUnary
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- The TM2 physical pair printer has precisely the numeric raw-code
shape of the repeated-leaf typed incidence code on certified inputs. -/
theorem caiFuCor76PowerPhysicalNumericProgram_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    physicalBooleanCSPBaseNumericProgram.run
      (caiFuCor76PowerPhysicalPairProgram.run input.val) =
        (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).toNumeric := by
  let target := caiFuCor76OneUnaryLeafCode input.val.1 input.val.2
  let printed := caiFuCor76OneUnaryRawRewrite input.val.1
  let leftRows := target.left.map
    (fun row => row.ports.map Fin.val)
  let rightRows := target.right.map
    (fun row => row.ports.map Fin.val)
  have hmajor := caiFuCor76OneUnaryLeafCode_sourceRightMajor
    P table ω input
  change (sidePorts target.right).map Fin.val =
    List.range target.edgeCount at hmajor
  have hflat : rightRows.flatten = List.range target.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have harities := caiFuCor76OneUnaryLeafCode_sourceRightPortLengths
    P table ω input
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
      _ = rightRows := splitLengths_flatten_map_length_oneUnary rightRows
  have hzero := caiFuCor76OneUnaryLeafCode_sourceZeroLabels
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
  rw [caiFuCor76PowerPhysicalPairProgram_sourceExact P table ω input,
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

/-- The standard-TM2 numeric printer transports to a typed output
`RawCode` because its encoded bytes agree with the explicit leaf code
on every certified source. -/
noncomputable def caiFuCor76PowerLeafSourceCodeProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table ω))
      RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76TargetLanguage table ω))
      rawCodeBitEncoding := by
  let numeric := physicalBooleanCSPBaseNumericProgram.comp
    caiFuCor76PowerPhysicalPairProgram
  let inputMap :
      FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table ω) →
      RawInstance × RawCode := Subtype.val
  let function :
      FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table ω) →
      RawCode := fun input =>
        caiFuCor76OneUnaryLeafCode input.val.1 input.val.2
  have hinput : ∀ input,
      SourceBits.encode (inputMap input) =
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuCor76TargetLanguage table ω)).encode input := by
    intro input
    rfl
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (numeric.run (inputMap input)) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [show numeric.run (inputMap input) =
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).toNumeric from by
        exact caiFuCor76PowerPhysicalNumericProgram_exact
          P table ω input]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      inputMap function hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      inputMap function hinput houtput numeric.polytime }

/-- The leaf source code program computes the one-unary leaf code. -/
@[simp] theorem caiFuCor76PowerLeafSourceCodeProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (caiFuCor76PowerLeafSourceCodeProgram P table ω).run input =
      caiFuCor76OneUnaryLeafCode input.val.1 input.val.2 := rfl

end SymPlGH.Bridge
