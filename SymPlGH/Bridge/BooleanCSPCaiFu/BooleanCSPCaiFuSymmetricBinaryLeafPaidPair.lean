module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPlanarValid
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedPhysicalPairProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedSourceCodeProgram

/-!
# Paid numeric and physical pair for one selected leaf pass

The TM2 program scans the numeric labels and physical right rows to
select the old incidence edges, prints the generic numeric unary rows,
and inserts the new leaf edges into the variable rotation rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuSymmetricBinaryLeafPaidPair := natBitEncoding
private abbrev L := listBitEncoding N_booleanCSPCaiFuSymmetricBinaryLeafPaidPair
abbrev BooleanCSPCaiFuSymmetricBinaryLeafPaidPair.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuSymmetricBinaryLeafPaidPair

/-- The paid fixed-label scanner returns exactly the selected
physical edge IDs for an arbitrary certified planar incidence source. -/
theorem caiFuBinarySelectedLeafSitesProgram_sourceExact
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel : ℕ) :
    (caiFuMixedSelectedLeafSitesProgram selectedLabel).run input.val =
      (caiFuMixedSelectedLeafSites input.val.1 input.val.2
        selectedLabel).map Fin.val := by
  let code := input.val.1
  let base := input.val.2
  have hlength : code.constraints.length = base.right.length :=
    (input.rowCounts P language).2.symm
  change (((zipFramedListsWithDefault RawConstraint.bitEncoding L []).run
      (code.constraints,
        caiFuCor76PowerRightRowsProgram.run base)).map
          (caiFuMixedSelectedLeafPairProgram
            selectedLabel).run).flatten = _
  rw [caiFuCor76PowerRightRowsProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    RawConstraint.bitEncoding L [] code.constraints
    (base.right.map fun row => row.ports.map Fin.val)
    (by simpa using hlength)]
  rw [List.zip_map_right]
  simp only [List.map_map, List.map_flatMap,
    caiFuMixedSelectedLeafSites, Function.comp_def]
  rw [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro pair _
  rcases pair with ⟨row, right⟩
  by_cases h : row.label = selectedLabel
  · simp [h]
  · simp [h]

/-- One standard-TM2 program prints the enlarged numeric CSP and the
left variable-rotation rows. -/
noncomputable def caiFuBinarySelectedPhysicalPairProgram
    (selectedLabel newLabel : ℕ) :
    Program (RawInstance × RawCode)
      PhysicalBooleanCSPBaseIncidence SourceBits
      physicalBooleanCSPBaseIncidenceBitEncoding := by
  let code : Program _ RawInstance SourceBits
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode SourceBits rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rewritten :=
    (caiFuBinarySelectedUnaryRawStepProgram selectedLabel newLabel).comp code
  let count := rawCodeEdgeCountProgram.comp base
  let sites := caiFuMixedSelectedLeafSitesProgram selectedLabel
  let indexed := (enumerateFramedList N_booleanCSPCaiFuSymmetricBinaryLeafPaidPair).comp sites
  let retained := count.fanout indexed
  let rows := rawIncidenceVariableRowsProgram.comp base
  let newRows := caiFuCor76PowerLeafRowsProgram.comp
    (retained.fanout rows)
  exact rewritten.fanout newRows

/-- The selected physical pair program writes the selected rewrite and its geometry. -/
@[simp] theorem caiFuBinarySelectedPhysicalPairProgram_run
    (selectedLabel newLabel : ℕ)
    (code : RawInstance) (base : RawCode) :
    (caiFuBinarySelectedPhysicalPairProgram selectedLabel newLabel).run
      (code, base) =
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel code,
        caiFuCor76PowerPrintedRows base.edgeCount
          ((caiFuMixedSelectedLeafSitesProgram
            selectedLabel).run (code, base))
          (base.left.map fun row => row.ports.map Fin.val)) := by
  simp [caiFuBinarySelectedPhysicalPairProgram,
    caiFuCor76PowerPrintedRows]

/-- On a certified source, the physical pair program prints exactly
the numeric rewrite and literal enlarged variable rotations. -/
theorem caiFuBinarySelectedPhysicalPairProgram_sourceExact
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel newLabel : ℕ) :
    (caiFuBinarySelectedPhysicalPairProgram
      selectedLabel newLabel).run input.val =
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
          input.val.1,
        (caiFuMixedSelectedLeafCode input.val.1 input.val.2
          selectedLabel).left.map
          (fun row => row.ports.map Fin.val)) := by
  rw [caiFuBinarySelectedPhysicalPairProgram_run,
    caiFuBinarySelectedLeafSitesProgram_sourceExact
      P language input selectedLabel,
    caiFuMixedSelectedPowerPrintedRows_exact]

private theorem splitLengths_flatten_map_length_binaryLeaf
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- The public physical serializer's numeric output is exactly the
explicit selected-leaf RawCode. This is the byte-level equation for
the typed RawCode source program. -/
theorem caiFuBinarySelectedPhysicalNumeric_exact
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel newLabel : ℕ) :
    let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel
    physicalBooleanCSPBaseNumericProgram.run
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
          input.val.1,
        target.left.map (fun row => row.ports.map Fin.val)) =
      target.toNumeric := by
  dsimp only
  let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
    selectedLabel
  let printed := caiFuBinarySelectedUnaryRawStep
    selectedLabel newLabel input.val.1
  let leftRows := target.left.map
    (fun row => row.ports.map Fin.val)
  let rightRows := target.right.map
    (fun row => row.ports.map Fin.val)
  have hmajor := (caiFuBinarySelectedLeafCode_sourceIncidence
    P language input selectedLabel).2.2
  change (sidePorts target.right).map Fin.val =
    List.range target.edgeCount at hmajor
  have hflat : rightRows.flatten = List.range target.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have harities := caiFuBinarySelectedLeafCode_rightPortLengths
    P language input selectedLabel newLabel
  change target.right.map (fun row => row.ports.length) =
    printed.constraints.map (fun row => row.scope.length) at harities
  have hcount : printed.scopeEntryCount = target.edgeCount :=
    caiFuBinarySelectedLeafCode_scopeEntryCount
      P language input selectedLabel newLabel
  have hsplit :
      (printed.constraints.map (fun row => row.scope.length)).splitLengths
        (List.range printed.scopeEntryCount) = rightRows := by
    calc
      _ = (rightRows.map List.length).splitLengths
          rightRows.flatten := by
            rw [hcount, ← hflat, ← harities]
            simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows :=
        splitLengths_flatten_map_length_binaryLeaf rightRows
  have hzero := caiFuBinarySelectedLeafCode_sourceZeroLabels
    P language input selectedLabel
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
  rw [physicalBooleanCSPBaseNumericProgram_run]
  change (printed.scopeEntryCount,
      (leftRows.map (fun ports => (0, ports)),
        ((printed.constraints.map (fun row => row.scope.length)).splitLengths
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

end SymPlGH.Bridge
