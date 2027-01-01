module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySurvivorCounts

/-!
# Right incidence coverage of actual equality-fusion output

The official encoded CSP source numbers each selected EQ₂ row by the
two consecutive right-major edges identified by its scope prefix.
Deleting that row and renumbering all other physical edges preserves
the once-per-edge right-shore incidence law in both the distinct and
self-equality branches.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The literal selected right row filters to the empty word under
the source's exact right-major edge IDs. -/
theorem FixedLanguageRawPlanarIncidenceSource.selectedEquality_rightFilterEmpty
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    let raw := input.val.2
    let row : Fin raw.right.length :=
      ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
    ((raw.right.get row).ports).filterMap
      (rightEqualitySurvivingPort raw.edgeCount
        (input.val.1.scopePrefixCount selected)
        (input.selectedEquality_secondEdgeBound P language
          selected first second hscope)) = [] := by
  dsimp
  apply rightEquality_selectedRightRow_filterMap_empty
  exact input.selected_equality_right_ports P language
    selected first second hscope

/-- Both physical output branches retain complete once-per-edge
right incidence for every surviving source occurrence. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_rightIncidence
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (edge : Fin (input.spliceEqualityCode P language
      selected first second hscope).edgeCount) :
    (sidePorts (input.spliceEqualityCode P language
      selected first second hscope).right).count edge = 1 := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  change (sidePorts (rightEqualityPhysicalSpliceCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope) row
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩).right).count edge = 1
  exact rightEqualityPhysicalSpliceCode_rightIncidence
    raw (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope) row _ _
    (input.incidence_counts P language).2
    (input.selectedEquality_rightFilterEmpty P language
      selected first second hscope) edge

/-- The self-equality branch has the identical right rows and the
identical once-per-edge certificate. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_rightIncidence
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (edge : Fin (input.selfEraseEqualityCode P language
      selected vertex hscope).edgeCount) :
    (sidePorts (input.selfEraseEqualityCode P language
      selected vertex hscope).right).count edge = 1 := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  change (sidePorts (rightEqualityPhysicalSelfEraseCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row).right).count edge = 1
  exact rightEqualityPhysicalSelfEraseCode_rightIncidence
    raw (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row
    (input.incidence_counts P language).2
    (input.selectedEquality_rightFilterEmpty P language
      selected vertex vertex hscope) edge

/-- The self-equality output keeps complete once-per-edge incidence on
the variable shore as well. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_leftIncidence
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (edge : Fin (input.selfEraseEqualityCode P language
      selected vertex hscope).edgeCount) :
    (sidePorts (input.selfEraseEqualityCode P language
      selected vertex hscope).left).count edge = 1 := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  change (sidePorts (rightEqualityPhysicalSelfEraseCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row).left).count edge = 1
  exact rightEqualityPhysicalSelfEraseCode_leftIncidence
    raw (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row
    (input.incidence_counts P language).1 edge

end SymPlGH.Bridge
