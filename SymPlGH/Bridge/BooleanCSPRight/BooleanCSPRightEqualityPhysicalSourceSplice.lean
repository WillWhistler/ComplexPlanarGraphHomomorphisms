module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSpliceCode

/-!
# The equality splice at an actual encoded planar CSP source

The generic row constructor is instantiated at the source's exact
right-major pair of edges. All indices below come from the checked
complete incidence code, including repeated equality labels and
arbitrary nullary or repeated-variable rows elsewhere.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The second port of the selected literal binary row is an actual
physical edge, even when its two variable IDs coincide. -/
theorem FixedLanguageRawPlanarIncidenceSource.selectedEquality_secondEdgeBound
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    input.val.1.scopePrefixCount selected + 1 < input.val.2.edgeCount := by
  obtain ⟨edge, hedge, _⟩ :=
    input.selected_equality_second_left_edge P language
      selected first second hscope
  rw [← hedge]
  exact edge.isLt

/-- The literal physical EQ₂ fusion word, retaining one empty numeric
variable row and deleting exactly the two selected physical edges. -/
def FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) : RawCode :=
  let raw := input.val.2
  let chosen : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let leftFirst : Fin raw.left.length :=
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
  let leftSecond : Fin raw.left.length :=
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩
  rightEqualityPhysicalSpliceCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope)
    chosen leftFirst leftSecond

/-- The physical output contains exactly as many numbered edges as
the numeric equality-fusion output contains scope occurrences. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_edgeCount
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    (input.spliceEqualityCode P language selected first second hscope).edgeCount =
      (input.val.1.eraseEqualityKeepSlot selected first second).scopeEntryCount := by
  rw [FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode,
    rightEqualityPhysicalSpliceCode_edgeCount]
  have htwo : (input.val.1.constraints.get selected).scope.length = 2 := by
    rw [hscope]
    rfl
  have hsize := input.val.1.eraseEqualityKeepSlot_scopeCount_binary
    selected first second htwo
  have hold := input.scopeEntryCount_eq_edgeCount P language
  simp only [RawInstance.scopeEntryCount] at hold ⊢
  simp [RawInstance.scopeOccurrenceRow] at hsize
  omega

/-- Every numeric variable still has a physical row; the removed
variable's row is an isolated placeholder. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_leftCount
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    (input.spliceEqualityCode P language selected first second hscope).left.length =
      (input.val.1.eraseEqualityKeepSlot selected first second).variableCount := by
  rw [FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode,
    rightEqualityPhysicalSpliceCode_left_length]
  exact (input.rowCounts P language).1

end SymPlGH.Bridge
