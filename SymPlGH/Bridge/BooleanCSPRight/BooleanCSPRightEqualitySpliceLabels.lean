module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctLeftCoverage

/-!
# Geometry labels of the equality-fusion incidence codes

The CSP incidence compiler uses label zero on every physical row.
Both EQ₂ output branches preserve that literal convention, including
the isolated placeholder left row and the selected right-row deletion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Deleting ports and renumbering edges never changes a row label. -/
@[simp] theorem rightEqualitySurvivingRow_label
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (row : Row edgeCount) :
    (rightEqualitySurvivingRow edgeCount blockStart hbinary row).label =
      row.label := rfl

/-- All left rows of the splice code have label zero. -/
theorem rightEqualityPhysicalSpliceCode_leftLabels_zero
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hzero : ∀ row ∈ base.left, row.label = 0) :
    ∀ row ∈ (rightEqualityPhysicalSpliceCode base blockStart
      hbinary selected first second).left, row.label = 0 := by
  intro row hrow
  change row ∈ rightEqualitySpliceLeftRows base
    blockStart hbinary first second at hrow
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
  by_cases hfirst : index = first
  · simpa only [hfirst, ite_true] using
      hzero (base.left.get first) (List.get_mem base.left first)
  · by_cases hsecond : index = second
    · have hs : second ≠ first := by
        intro h
        exact hfirst (hsecond.trans h)
      simpa only [hsecond, hs, ite_false, ite_true] using
        hzero (base.left.get second) (List.get_mem base.left second)
    · simpa only [hfirst, hsecond, ite_false,
        rightEqualitySurvivingRow_label] using
        hzero (base.left.get index) (List.get_mem base.left index)

/-- All right rows of the splice code have label zero. -/
theorem rightEqualityPhysicalSpliceCode_rightLabels_zero
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hzero : ∀ row ∈ base.right, row.label = 0) :
    ∀ row ∈ (rightEqualityPhysicalSpliceCode base blockStart
      hbinary selected first second).right, row.label = 0 := by
  intro row hrow
  change row ∈ rightEqualitySpliceRightRows base
    blockStart hbinary selected at hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  exact hzero old (List.mem_of_mem_eraseIdx hold)

/-- All left rows of the self-erase code have label zero. -/
theorem rightEqualityPhysicalSelfEraseCode_leftLabels_zero
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hzero : ∀ row ∈ base.left, row.label = 0) :
    ∀ row ∈ (rightEqualityPhysicalSelfEraseCode base blockStart
      hbinary selected).left, row.label = 0 := by
  intro row hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  exact hzero old hold

/-- All right rows of the self-erase code have label zero. -/
theorem rightEqualityPhysicalSelfEraseCode_rightLabels_zero
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hzero : ∀ row ∈ base.right, row.label = 0) :
    ∀ row ∈ (rightEqualityPhysicalSelfEraseCode base blockStart
      hbinary selected).right, row.label = 0 := by
  intro row hrow
  change row ∈ rightEqualitySpliceRightRows base
    blockStart hbinary selected at hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  exact hzero old (List.mem_of_mem_eraseIdx hold)

/-- Both physical shores of an actual distinct-variable equality
splice retain the official zero geometry label convention. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_labels_zero
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    (∀ row ∈ (input.spliceEqualityCode P language
      selected first second hscope).left, row.label = 0) ∧
    (∀ row ∈ (input.spliceEqualityCode P language
      selected first second hscope).right, row.label = 0) := by
  let raw := input.val.2
  let selectedRow : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let firstRow : Fin raw.left.length :=
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
  let secondRow : Fin raw.left.length :=
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩
  exact ⟨rightEqualityPhysicalSpliceCode_leftLabels_zero raw
      (input.val.1.scopePrefixCount selected)
      (input.selectedEquality_secondEdgeBound P language
        selected first second hscope)
      selectedRow firstRow secondRow (input.leftLabels_zero P language),
    rightEqualityPhysicalSpliceCode_rightLabels_zero raw
      (input.val.1.scopePrefixCount selected)
      (input.selectedEquality_secondEdgeBound P language
        selected first second hscope)
      selectedRow firstRow secondRow (input.rightLabels_zero P language)⟩

/-- Both physical shores of an actual self-equality erasure also
retain the official zero geometry label convention. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_labels_zero
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) :
    (∀ row ∈ (input.selfEraseEqualityCode P language
      selected vertex hscope).left, row.label = 0) ∧
    (∀ row ∈ (input.selfEraseEqualityCode P language
      selected vertex hscope).right, row.label = 0) := by
  let raw := input.val.2
  let selectedRow : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  exact ⟨rightEqualityPhysicalSelfEraseCode_leftLabels_zero raw
      (input.val.1.scopePrefixCount selected)
      (input.selectedEquality_secondEdgeBound P language
        selected vertex vertex hscope)
      selectedRow (input.leftLabels_zero P language),
    rightEqualityPhysicalSelfEraseCode_rightLabels_zero raw
      (input.val.1.scopePrefixCount selected)
      (input.selectedEquality_secondEdgeBound P language
        selected vertex vertex hscope)
      selectedRow (input.rightLabels_zero P language)⟩

end SymPlGH.Bridge
