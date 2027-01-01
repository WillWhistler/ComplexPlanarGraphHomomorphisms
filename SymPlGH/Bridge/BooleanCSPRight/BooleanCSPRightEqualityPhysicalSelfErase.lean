module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSourceSplice

/-!
# Physical erasure of a self-equality row

When EQ₂'s two ports name the same variable, its value is one on every
Boolean assignment. The numeric compiler erases that row without a
variable fusion or scalar correction. The corresponding physical word
removes its two distinct incidence edges from that one variable row;
all other cyclic rows retain their order. This is the raw object for
the loop-erasure branch of the planar certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Delete both selected physical edges while retaining every old
variable vertex and its remaining cyclic port order. -/
def rightEqualityPhysicalSelfEraseCode
    (base : RawCode)
    (blockStart : ℕ) (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) : RawCode where
  edgeCount := base.edgeCount - 2
  left := base.left.map
    (rightEqualitySurvivingRow base.edgeCount blockStart hbinary)
  right := rightEqualitySpliceRightRows base blockStart hbinary selected

/-- Erasing a self equality removes two edges. -/
@[simp] theorem rightEqualityPhysicalSelfEraseCode_edgeCount
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) :
    (rightEqualityPhysicalSelfEraseCode base blockStart hbinary
      selected).edgeCount = base.edgeCount - 2 := rfl

/-- The self-erase code has as many left rows as the base code. -/
@[simp] theorem rightEqualityPhysicalSelfEraseCode_left_length
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) :
    (rightEqualityPhysicalSelfEraseCode base blockStart hbinary
      selected).left.length = base.left.length := by
  simp [rightEqualityPhysicalSelfEraseCode]

/-- Erasing a self equality removes one right row. -/
@[simp] theorem rightEqualityPhysicalSelfEraseCode_right_length
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) :
    (rightEqualityPhysicalSelfEraseCode base blockStart hbinary
      selected).right.length = base.right.length - 1 := by
  simp [rightEqualityPhysicalSelfEraseCode,
    rightEqualitySpliceRightRows,
    List.length_eraseIdx_of_lt selected.isLt]

/-- Every variable row in the self-equality case is the original
ordered row with the two physical incidence edges deleted. -/
theorem rightEqualityPhysicalSelfEraseCode_leftRow
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) (index : ℕ) :
    (rightEqualityPhysicalSelfEraseCode base blockStart hbinary
      selected).left[index]? =
      (base.left[index]?).map
        (rightEqualitySurvivingRow base.edgeCount blockStart hbinary) := by
  change ((base.left.map (rightEqualitySurvivingRow base.edgeCount
    blockStart hbinary))[index]?) = _
  rw [List.getElem?_map]

/-- The complete variable-shore port word is a filter and canonical
reindexing of the source's physical incidence edges. -/
theorem rightEqualityPhysicalSelfEraseCode_leftPorts
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) :
    sidePorts (rightEqualityPhysicalSelfEraseCode base blockStart
      hbinary selected).left =
      (sidePorts base.left).filterMap
        (rightEqualitySurvivingPort base.edgeCount blockStart hbinary) := by
  simp only [rightEqualityPhysicalSelfEraseCode,
    sidePorts, List.flatMap_map, rightEqualitySurvivingRow,
    rightEqualitySurvivingPorts, List.filterMap_flatMap]

/-- The actual encoded-source self-equality output word. -/
def FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) : RawCode :=
  let raw := input.val.2
  let chosen : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  rightEqualityPhysicalSelfEraseCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) chosen

/-- The self-equality output has the exact flattened occurrence edge
count of the numeric scalar-one compiler. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEquality_edgeCount
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) :
    (input.selfEraseEqualityCode P language selected vertex hscope).edgeCount =
        (input.val.1.eraseEqualityKeepSlot selected vertex vertex).scopeEntryCount := by
  change input.val.2.edgeCount - 2 = _
  have htwo : (input.val.1.constraints.get selected).scope.length = 2 := by
    rw [hscope]
    rfl
  have hsize := input.val.1.eraseEqualityKeepSlot_scopeCount_binary
    selected vertex vertex htwo
  have hold := input.scopeEntryCount_eq_edgeCount P language
  simp only [RawInstance.scopeEntryCount] at hold ⊢
  simp [RawInstance.scopeOccurrenceRow] at hsize
  omega

end SymPlGH.Bridge
