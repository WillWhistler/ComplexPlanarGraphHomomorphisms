module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityLeftOwner
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint

/-!
# Scope scan after a physical right equality row is erased

The numeric CSP splice and physical edge renaming use the same old
survivor edge. These theorems identify each new left-row owner with
the corresponding redirected CSP scope entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Erasing a self-equality row keeps every surviving scope edge on
its original variable row. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEquality_leftScopeAt
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (index : Fin input.val.1.variableCount)
    (edge : Fin (input.val.2.edgeCount - 2))
    (hmem : edge ∈ (((input.selfEraseEqualityCode P language
      selected vertex hscope).left[index.val]?).map Row.ports).getD []) :
    (input.val.1.eraseEqualityKeepSlot selected vertex vertex).scopeOccurrenceRow[
      edge.val]? = some index.val := by
  let raw := input.val.2
  let blockStart := input.val.1.scopePrefixCount selected
  let hbinary := input.selectedEquality_secondEdgeBound P language
    selected vertex vertex hscope
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let oldRow : Fin raw.left.length :=
    ⟨index.val, by rw [(input.rowCounts P language).1]; exact index.isLt⟩
  let old := rightEqualityOldSurvivor raw.edgeCount blockStart hbinary edge
  have hmem' : edge ∈ (((rightEqualityPhysicalSelfEraseCode raw
      blockStart hbinary row).left[index.val]?).map Row.ports).getD [] := by
    exact hmem
  have hOld : old.val ∈ (raw.left.get oldRow).ports :=
    (rightEqualityPhysicalSelfEraseCode_leftRow_mem_iff
      raw blockStart hbinary row oldRow edge).mp hmem'
  have hscopeOld : input.val.1.scopeOccurrenceRow[old.val.val]? =
      some index.val := by
    simpa only [oldRow] using
      input.source_left_edge_scope P language oldRow old.val hOld
  have hscopeNew := input.val.1.eraseEqualityKeepSlot_scopeAtOldEdge
    selected vertex vertex hscope edge.val
  rw [← rightEqualityOldSurvivor_val raw.edgeCount blockStart
    hbinary edge, hscopeOld] at hscopeNew
  by_cases hsame : index.val = vertex.val
  · simpa [hsame] using hscopeNew
  · simpa [hsame] using hscopeNew

/-- At distinct endpoints, the two old variable rows are joined at
their selected corners and every surviving scope occurrence is
redirected to the first variable. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEquality_leftScopeAt
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hne : first ≠ second)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (index : Fin input.val.1.variableCount)
    (edge : Fin (input.val.2.edgeCount - 2))
    (hmem : edge ∈ (((input.spliceEqualityCode P language
      selected first second hscope).left[index.val]?).map Row.ports).getD []) :
    (input.val.1.eraseEqualityKeepSlot selected first second).scopeOccurrenceRow[
      edge.val]? = some index.val := by
  let raw := input.val.2
  let blockStart := input.val.1.scopePrefixCount selected
  let hbinary := input.selectedEquality_secondEdgeBound P language
    selected first second hscope
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let firstRow : Fin raw.left.length :=
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
  let secondRow : Fin raw.left.length :=
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩
  let old := rightEqualityOldSurvivor raw.edgeCount blockStart hbinary edge
  have hscopeNew := input.val.1.eraseEqualityKeepSlot_scopeAtOldEdge
    selected first second hscope edge.val
  rw [← rightEqualityOldSurvivor_val raw.edgeCount blockStart
    hbinary edge] at hscopeNew
  by_cases hfirst : index = first
  · subst index
    have hmem' : edge ∈ (((rightEqualitySpliceLeftRows raw
      blockStart hbinary firstRow secondRow)[first.val]?).map
        Row.ports).getD [] := hmem
    rcases (rightEqualityPhysicalSpliceCode_firstRow_mem_iff
      raw blockStart hbinary row firstRow secondRow edge).mp hmem'
      with holdFirst | holdSecond
    · have hscopeOld : input.val.1.scopeOccurrenceRow[old.val.val]? =
          some first.val := by
        simpa only [firstRow] using input.source_left_edge_scope P language
          firstRow old.val holdFirst
      rw [hscopeOld] at hscopeNew
      have hneVal : first.val ≠ second.val := by
        intro heq
        exact hne (Fin.ext heq)
      simpa [hneVal] using hscopeNew
    · have hscopeOld : input.val.1.scopeOccurrenceRow[old.val.val]? =
          some second.val := by
        simpa only [secondRow] using input.source_left_edge_scope P language
          secondRow old.val holdSecond
      rw [hscopeOld] at hscopeNew
      simp at hscopeNew
      exact hscopeNew
  · by_cases hsecond : index = second
    · subst index
      have hrowsNe : firstRow ≠ secondRow := by
        intro heq
        apply hne
        have hv : first.val = second.val := by
          simpa only [firstRow, secondRow] using congrArg Fin.val heq
        exact Fin.ext hv
      have hmem' : edge ∈ (((rightEqualitySpliceLeftRows raw
        blockStart hbinary firstRow secondRow)[second.val]?).map
          Row.ports).getD [] := hmem
      exact False.elim ((rightEqualityPhysicalSpliceCode_secondRow_not_mem
        raw blockStart hbinary row firstRow secondRow hrowsNe edge) hmem')
    · let oldRow : Fin raw.left.length :=
        ⟨index.val, by rw [(input.rowCounts P language).1]; exact index.isLt⟩
      have hfirstRow : oldRow ≠ firstRow := by
        intro heq
        apply hfirst
        have hv : index.val = first.val := by
          simpa only [oldRow, firstRow] using congrArg Fin.val heq
        exact Fin.ext hv
      have hsecondRow : oldRow ≠ secondRow := by
        intro heq
        apply hsecond
        have hv : index.val = second.val := by
          simpa only [oldRow, secondRow] using congrArg Fin.val heq
        exact Fin.ext hv
      have hmem' : edge ∈ (((rightEqualitySpliceLeftRows raw
        blockStart hbinary firstRow secondRow)[index.val]?).map
          Row.ports).getD [] := hmem
      have hold := (rightEqualityPhysicalSpliceCode_otherRow_mem_iff
        raw blockStart hbinary row firstRow secondRow oldRow
          hfirstRow hsecondRow edge).mp hmem'
      have hscopeOld : input.val.1.scopeOccurrenceRow[old.val.val]? =
          some index.val := by
        simpa only [oldRow] using input.source_left_edge_scope P language
          oldRow old.val hold
      rw [hscopeOld] at hscopeNew
      have hneVal : index.val ≠ second.val := by
        intro heq
        exact hsecond (Fin.ext heq)
      simpa [hneVal] using hscopeNew

end SymPlGH.Bridge
