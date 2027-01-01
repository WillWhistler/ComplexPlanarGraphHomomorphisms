module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityLeftScopeScan
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawRotationCoverageOfCompleteCode

/-!
# Physical CSP rotation scan for equality fusion

The standard checker needs an ordered left-row scan and once-per-edge
coverage. The pointwise owner laws supply the scan after either
physical EQ₂ deletion branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- A complete raw code with exact CSP scope readout on every left
port passes the standard source-paid physical rotation checker. -/
theorem physicalRawRotationValidity_of_completeScopeAt
    (code : RawInstance) (raw : RawCode)
    (hrows : raw.left.length = code.variableCount)
    (hsize : code.scopeOccurrenceRow.length = raw.edgeCount)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1)
    (hscopeAt : ∀ (i : Fin raw.left.length)
      (edge : Fin raw.edgeCount),
      edge ∈ (raw.left.get i).ports →
        code.scopeOccurrenceRow[edge.val]? = some i.val) :
    physicalRawRotationValidityProgram.run
      (code, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
  apply physicalRawRotationValidity_of_completeScan
    code raw hrows hsize hleft
  intro triple htriple
  have hmem : triple ∈ nestedFramedPositions
      (raw.left.map (fun row => row.ports.map Fin.val)) := htriple
  unfold nestedFramedPositions at hmem
  obtain ⟨inner, houter, hinner⟩ := List.mem_flatten.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp houter
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hinner
  have hiRaw : i < raw.left.length := by simpa using hi
  let index : Fin raw.left.length := ⟨i, hiRaw⟩
  have hjRaw : j < (raw.left.get index).ports.length := by
    simpa [index, List.get_eq_getElem] using hj
  have hport :
      (raw.left.get index).ports[j]'hjRaw ∈
        (raw.left.get index).ports := by
    exact List.getElem_mem _
  have hscope := hscopeAt index
    ((raw.left.get index).ports[j]'hjRaw) hport
  simpa [index, List.getElem_map] using hscope

/-- The actual self-equality output passes the physical CSP rotation
checker with unchanged variable positions. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEquality_rotationAccepted
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) :
    let code := input.val.1.eraseEqualityKeepSlot selected vertex vertex
    let raw := input.selfEraseEqualityCode P language selected vertex hscope
    physicalRawRotationValidityProgram.run
      (code, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
  dsimp
  let code := input.val.1.eraseEqualityKeepSlot selected vertex vertex
  let raw := input.selfEraseEqualityCode P language selected vertex hscope
  have hrows : raw.left.length = code.variableCount := by
    simpa [raw, code, FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode,
      rightEqualityPhysicalSelfEraseCode,
      RawInstance.eraseEqualityKeepSlot] using
      (input.rowCounts P language).1
  have hsize : code.scopeOccurrenceRow.length = raw.edgeCount := by
    simpa [code, raw, RawInstance.scopeEntryCount,
      RawInstance.scopeOccurrenceRow] using
      (input.selfEraseEquality_edgeCount P language
        selected vertex hscope).symm
  apply physicalRawRotationValidity_of_completeScopeAt
    code raw hrows hsize
    (input.selfEraseEqualityCode_leftIncidence P language
      selected vertex hscope)
  intro row edge hmem
  let index : Fin input.val.1.variableCount :=
    ⟨row.val, by
      have hbound : row.val < code.variableCount := by
        rw [← hrows]
        exact row.isLt
      simpa [code, RawInstance.eraseEqualityKeepSlot] using hbound⟩
  have hmem' : edge ∈ ((raw.left[row.val]?).map Row.ports).getD [] := by
    rw [List.getElem?_eq_getElem row.isLt]
    simpa using hmem
  have hread := input.selfEraseEquality_leftScopeAt P language
    selected vertex hscope index edge hmem'
  simpa [raw, code, index] using hread

/-- For two distinct equality endpoints, the joined row passes the
same standard checker with the second numeric variable kept isolated. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEquality_rotationAccepted
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hne : first ≠ second)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    let code := input.val.1.eraseEqualityKeepSlot selected first second
    let raw := input.spliceEqualityCode P language selected first second hscope
    physicalRawRotationValidityProgram.run
      (code, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
  dsimp
  let code := input.val.1.eraseEqualityKeepSlot selected first second
  let raw := input.spliceEqualityCode P language selected first second hscope
  have hrows : raw.left.length = code.variableCount :=
    input.spliceEqualityCode_leftCount P language
      selected first second hscope
  have hsize : code.scopeOccurrenceRow.length = raw.edgeCount := by
    simpa [code, raw, RawInstance.scopeEntryCount,
      RawInstance.scopeOccurrenceRow] using
      (input.spliceEqualityCode_edgeCount P language
        selected first second hscope).symm
  apply physicalRawRotationValidity_of_completeScopeAt
    code raw hrows hsize
    (input.spliceEqualityCode_leftIncidence P language
      selected first second hne hscope)
  intro row edge hmem
  let index : Fin input.val.1.variableCount :=
    ⟨row.val, by
      have hbound : row.val < code.variableCount := by
        rw [← hrows]
        exact row.isLt
      simpa [code, RawInstance.eraseEqualityKeepSlot] using hbound⟩
  have hmem' : edge ∈ ((raw.left[row.val]?).map Row.ports).getD [] := by
    rw [List.getElem?_eq_getElem row.isLt]
    simpa using hmem
  have hread := input.spliceEquality_leftScopeAt P language
    selected first second hne hscope index edge hmem'
  simpa [raw, code, index] using hread

end SymPlGH.Bridge
