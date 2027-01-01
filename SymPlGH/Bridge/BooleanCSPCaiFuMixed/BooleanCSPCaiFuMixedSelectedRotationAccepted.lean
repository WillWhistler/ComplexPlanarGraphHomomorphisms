module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedScopeAlignment
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRotationAccepted

/-!
# Rotation-checker acceptance for selected exceptional leaves

Each old incidence edge keeps its source variable. Each appended
unary edge inherits the variable of the selected old edge where its
physical leaf is attached. The costed physical rotation checker
therefore accepts the exact printed variable rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

private theorem caiFuMixedSelectedPowerLeaf_mem_site
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (old : Fin base.edgeCount) (target : Fin
      (base.edgeCount + sites.length))
    (hmem : target ∈ caiFuCor76PowerLeavesAt base sites old) :
    ∃ index : Fin sites.length,
      target = caiFuCor76PowerNewEdge base sites.length index ∧
      sites[index.val] = old := by
  obtain ⟨index, hfilter, htarget⟩ := List.mem_map.mp hmem
  refine ⟨index, htarget.symm, ?_⟩
  have hp := (List.mem_filter.mp hfilter).2
  simpa using hp

private theorem caiFuMixedSelectedLeafRow_scan
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ)
    (row : Fin
      (caiFuMixedSelectedLeafCode input.val.1 input.val.2
        P.palette.right.length).left.length)
    (id : ℕ)
    (hmem : id ∈
      ((caiFuMixedSelectedLeafCode input.val.1 input.val.2
        P.palette.right.length).left.get row).ports.map Fin.val) :
    (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels input.val.1).scopeOccurrenceRow[id]? =
      some row.val := by
  let source := input.val.1
  let base := input.val.2
  let sites := caiFuMixedSelectedLeafSites source base
    P.palette.right.length
  let target := caiFuMixedSelectedLeafCode source base
    P.palette.right.length
  let originalRow : Fin base.left.length :=
    ⟨row.val, by
      simpa only [caiFuMixedSelectedLeafCode_left_length]
        using row.isLt⟩
  have hports :
      (target.left.get row).ports =
        ((base.left.get originalRow).ports.flatMap fun edge =>
          caiFuCor76PowerOldEdge base sites.length edge ::
            caiFuCor76PowerLeavesAt base sites edge) := by
    change ((base.left.map
      (caiFuCor76PowerLeafLeftRow base sites))[row.val]).ports = _
    rw [List.getElem_map]
    rfl
  obtain ⟨targetEdge, htarget, hid⟩ := List.mem_map.mp hmem
  rw [hports] at htarget
  obtain ⟨old, hold, hpiece⟩ := List.mem_flatMap.mp htarget
  have hsource := input.source_left_edge_scope P
    (caiFuCor76MixedLanguage P table) originalRow old hold
  rcases List.mem_cons.mp hpiece with hfirst | hleaf
  · subst targetEdge
    rw [← hid]
    change (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels source).scopeOccurrenceRow[old.val]? =
      some row.val
    have hsourceSize : source.scopeOccurrenceRow.length =
        base.edgeCount := by
      simpa [RawInstance.scopeOccurrenceRow,
        RawInstance.scopeEntryCount] using
        input.scopeEntryCount_eq_edgeCount P
          (caiFuCor76MixedLanguage P table)
    have hlt : old.val < source.scopeOccurrenceRow.length := by
      rw [hsourceSize]
      exact old.isLt
    rw [caiFuMixedSelectedRawRewrite_scopeOccurrenceRow
      P.palette.right.length replacementLabel unaryLabels source
      (fun item hmem hlabel =>
        caiFuMixedSelected_sourceExceptionalArity
          P table input item hmem hlabel)]
    rw [List.getElem?_append_left hlt]
    exact hsource
  · obtain ⟨index, htargetEq, hsiteEq⟩ :=
      caiFuMixedSelectedPowerLeaf_mem_site
        base sites old targetEdge hleaf
    subst targetEdge
    rw [← hid]
    change (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels source).scopeOccurrenceRow[
        base.edgeCount + index.val]? = some row.val
    rw [caiFuMixedSelectedLeaf_newScopeAt
      P table input replacementLabel unaryLabels index]
    change source.scopeOccurrenceRow[sites[index.val].val]? =
      some originalRow.val
    rw [hsiteEq]
    exact hsource

private theorem caiFuMixedSelectedNestedScan_of_rows
    (source : List ℕ) (rows : List (List ℕ))
    (hrows : ∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
      id ∈ rows[i] → source[id]? = some i) :
    ∀ triple ∈ nestedFramedPositions rows,
      source[triple.2.2]? = some triple.1 := by
  intro triple hmem
  obtain ⟨inner, houter, hinner⟩ := List.mem_flatten.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp houter
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hinner
  exact hrows i hi rows[i][j] (List.getElem_mem hj)

/-- The standard-TM2 physical variable-rotation checker accepts
every certified mixed source after selective exceptional leaf insertion. -/
theorem caiFuMixedSelectedLeafCode_rotationAccepted
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    physicalRawRotationValidityProgram.run
      (caiFuMixedSelectedRawRewrite P.palette.right.length
        replacementLabel unaryLabels input.val.1,
        (caiFuMixedSelectedLeafCode input.val.1 input.val.2
          P.palette.right.length).left.map
          (fun row => row.ports.map Fin.val)) = true := by
  let source := input.val.1
  let base := input.val.2
  let target := caiFuMixedSelectedLeafCode source base
    P.palette.right.length
  let printed := caiFuMixedSelectedRawRewrite P.palette.right.length
    replacementLabel unaryLabels source
  have hrows : target.left.length = printed.variableCount := by
    rw [caiFuMixedSelectedLeafCode_left_length]
    exact (input.rowCounts P
      (caiFuCor76MixedLanguage P table)).1
  have hsize : printed.scopeOccurrenceRow.length =
      target.edgeCount := by
    simpa [printed, target, RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using
      caiFuMixedSelected_sourceScopeEntryCount
        P table input replacementLabel unaryLabels
  have hleft : ∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1 := by
    exact caiFuMixedSelectedLeafCode_leftIncidence
      source base P.palette.right.length
      (input.incidence_counts P
        (caiFuCor76MixedLanguage P table)).1
  have hscan : ∀ triple ∈ nestedFramedPositions
      (target.left.map (fun row => row.ports.map Fin.val)),
        printed.scopeOccurrenceRow[triple.2.2]? =
          some triple.1 := by
    apply caiFuMixedSelectedNestedScan_of_rows
    intro i hi id hmem
    let row : Fin target.left.length :=
      ⟨i, by simpa only [List.length_map] using hi⟩
    have hrow :
        (target.left.map (fun current =>
          current.ports.map Fin.val))[i] =
            (target.left.get row).ports.map Fin.val := by
      simp [row, List.get_eq_getElem]
    rw [hrow] at hmem
    exact caiFuMixedSelectedLeafRow_scan
      P table input replacementLabel unaryLabels row id hmem
  exact physicalRawRotationValidity_of_completeScan
    printed target hrows hsize hleft hscan

end SymPlGH.Bridge
