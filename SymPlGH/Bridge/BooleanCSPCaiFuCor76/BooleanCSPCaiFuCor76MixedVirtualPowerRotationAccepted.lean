module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerScopeAlignment
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRotationAccepted

/-!
# Physical rotation acceptance for the mixed virtual unary leaf code

Every old edge retains its source variable; each new leaf receives
that variable at its attachment site. The exact appended scope row
therefore passes the official physical variable-rotation checker.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

private theorem mixedPowerLeaf_mem_site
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

private theorem caiFuCor76MixedPowerLeafRow_scan
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right))
    (row : Fin
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).left.length)
    (id : ℕ)
    (hmem : id ∈
      ((caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).left.get row).ports.map Fin.val) :
    (caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length namedUnaryLabel
      input.val.1).scopeOccurrenceRow[id]? =
      some row.val := by
  let source := input.val.1
  let base := input.val.2
  let sites := caiFuCor76MixedPowerLeafSites
    P.palette.right.length source base
  let target := caiFuCor76MixedPowerLeafCode
    P.palette.right.length source base
  let originalRow : Fin base.left.length :=
    ⟨row.val, by
      simpa only [caiFuCor76MixedPowerLeafCode_left_length]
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
    (languageOfList
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right)
    originalRow old hold
  rcases List.mem_cons.mp hpiece with hfirst | hleaf
  · subst targetEdge
    rw [← hid]
    change (caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length namedUnaryLabel
      source).scopeOccurrenceRow[old.val]? =
      some row.val
    have hsourceSize : source.scopeOccurrenceRow.length =
        base.edgeCount := by
      simpa [RawInstance.scopeOccurrenceRow,
        RawInstance.scopeEntryCount] using
        input.scopeEntryCount_eq_edgeCount P
          (languageOfList
            (caiFuCor76MixedVirtualPresentation P table ω
              ).palette.right)
    have hlt : old.val < source.scopeOccurrenceRow.length := by
      rw [hsourceSize]
      exact old.isLt
    rw [caiFuCor76MixedVirtualPowerRewrite_scopeOccurrenceRow]
    rw [List.getElem?_append_left hlt]
    exact hsource
  · obtain ⟨index, htargetEq, hsiteEq⟩ :=
      mixedPowerLeaf_mem_site base sites old targetEdge hleaf
    subst targetEdge
    rw [← hid]
    change (caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length namedUnaryLabel
      source).scopeOccurrenceRow[base.edgeCount + index.val]? =
      some row.val
    rw [caiFuCor76MixedPowerLeaf_newScopeAt
      P table ω namedUnaryLabel input index]
    change source.scopeOccurrenceRow[sites[index.val].val]? =
      some originalRow.val
    rw [hsiteEq]
    exact hsource

private theorem mixedPowerNestedScan_of_rows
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

/-- The actual standard-TM2 variable-rotation checker accepts the
literal repeated-leaf mixed incidence code. -/
theorem caiFuCor76MixedPowerLeafCode_rotationAccepted
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    physicalRawRotationValidityProgram.run
      (caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length namedUnaryLabel input.val.1,
        (caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2).left.map
          (fun row => row.ports.map Fin.val)) = true := by
  let source := input.val.1
  let base := input.val.2
  let target := caiFuCor76MixedPowerLeafCode
    P.palette.right.length source base
  let printed := caiFuCor76MixedVirtualPowerRewrite
    P.palette.right.length namedUnaryLabel source
  have hrows : target.left.length = printed.variableCount := by
    rw [caiFuCor76MixedPowerLeafCode_left_length]
    exact (input.rowCounts P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω
          ).palette.right)).1
  have hsize : printed.scopeOccurrenceRow.length =
      target.edgeCount :=
    caiFuCor76MixedVirtualPowerRewrite_scopeCount_source
      P table ω namedUnaryLabel input
  have hleft : ∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1 :=
    (caiFuCor76MixedPowerLeafCode_sourceIncidence
      P table ω input).1
  have hscan : ∀ triple ∈ nestedFramedPositions
      (target.left.map (fun row => row.ports.map Fin.val)),
        printed.scopeOccurrenceRow[triple.2.2]? =
          some triple.1 := by
    apply mixedPowerNestedScan_of_rows
    intro i hi id hmem
    let row : Fin target.left.length :=
      ⟨i, by simpa only [List.length_map] using hi⟩
    have hrow :
        (target.left.map (fun current =>
          current.ports.map Fin.val))[i] =
            (target.left.get row).ports.map Fin.val := by
      simp [row, List.get_eq_getElem]
    rw [hrow] at hmem
    exact caiFuCor76MixedPowerLeafRow_scan
      P table ω namedUnaryLabel input row id hmem
  exact physicalRawRotationValidity_of_completeScan
    printed target hrows hsize hleft hscan

end SymPlGH.Bridge
