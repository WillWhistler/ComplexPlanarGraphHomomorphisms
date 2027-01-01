module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSelfErase

/-!
# Incidence multiplicity through the equality edge survivor map

The selected two physical edge IDs are removed; every other edge is
renumbered by an explicit equivalence. A surviving new edge has the
same multiplicity in a filtered physical port word as its unique old
edge had in the unfiltered source word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The old numbered edge corresponding to a new edge, with its proof
that it is neither selected incidence edge. -/
def rightEqualityOldSurvivor
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : Fin (edgeCount - 2)) :
    {old : Fin edgeCount // old.val ≠ blockStart ∧
      old.val ≠ blockStart + 1} :=
  rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary edge

private theorem newEdge_eq_iff_oldEdge_eq
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (old : Fin edgeCount)
    (h : old.val ≠ blockStart ∧ old.val ≠ blockStart + 1)
    (newEdge : Fin (edgeCount - 2)) :
    rightEqualityNewEdge edgeCount blockStart hbinary ⟨old, h⟩ = newEdge ↔
      old = (rightEqualityOldSurvivor edgeCount blockStart
        hbinary newEdge).val := by
  let e := rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary
  change e.symm ⟨old, h⟩ = newEdge ↔ old = (e newEdge).val
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext_iff

/-- Filtering a list of old physical edges preserves the count of
each surviving old edge under the canonical new numbering. -/
theorem rightEqualitySurvivingPorts_count
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) (newEdge : Fin (edgeCount - 2)) :
    (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).count
        newEdge =
      ports.count (rightEqualityOldSurvivor edgeCount blockStart
        hbinary newEdge).val := by
  induction ports with
  | nil => rfl
  | cons old rest ih =>
      simp only [rightEqualitySurvivingPorts] at ih
      by_cases h : old.val ≠ blockStart ∧ old.val ≠ blockStart + 1
      · simp only [rightEqualitySurvivingPorts, List.filterMap_cons,
          rightEqualitySurvivingPort, dite_eq_left h, List.count_cons]
        rw [ih]
        congr 1
        simp only [beq_iff_eq]
        have hmatch := newEdge_eq_iff_oldEdge_eq
          edgeCount blockStart hbinary old h newEdge
        by_cases heq : rightEqualityNewEdge edgeCount
            blockStart hbinary ⟨old, h⟩ = newEdge
        · simp only [ite_eq_left heq,
            ite_eq_left (hmatch.mp heq)]
        · simp only [ite_eq_right heq,
            ite_eq_right (fun hother => heq (hmatch.mpr hother))]
      · simp only [rightEqualitySurvivingPorts, List.filterMap_cons,
          rightEqualitySurvivingPort, dite_eq_right h]
        rw [List.count_cons, ih]
        have hne : old ≠ (rightEqualityOldSurvivor edgeCount
            blockStart hbinary newEdge).val := by
          intro heq
          apply h
          simpa [heq] using
            (rightEqualityOldSurvivor edgeCount
              blockStart hbinary newEdge).property
        simp [hne]

/-- A once-covered old incidence edge is once-covered after the
selected pair is deleted and all surviving edges are reindexed. -/
theorem rightEqualitySurvivingPorts_count_one
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount))
    (honce : ∀ edge : Fin edgeCount, ports.count edge = 1)
    (newEdge : Fin (edgeCount - 2)) :
    (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).count
      newEdge = 1 := by
  rw [rightEqualitySurvivingPorts_count]
  exact honce _

/-- A new edge occurs in a filtered physical row exactly when its
unique old survivor edge occurred there. -/
theorem rightEqualitySurvivingPorts_mem_iff
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) (newEdge : Fin (edgeCount - 2)) :
    newEdge ∈ rightEqualitySurvivingPorts edgeCount blockStart hbinary ports ↔
      (rightEqualityOldSurvivor edgeCount blockStart hbinary newEdge).val ∈
        ports := by
  constructor
  · intro hmem
    obtain ⟨old, hold, hread⟩ := List.mem_filterMap.mp hmem
    change rightEqualitySurvivingPort edgeCount blockStart
      hbinary old = some newEdge at hread
    by_cases h : old.val ≠ blockStart ∧ old.val ≠ blockStart + 1
    · simp only [rightEqualitySurvivingPort, dite_eq_left h,
        Option.some.injEq] at hread
      have heq := (newEdge_eq_iff_oldEdge_eq
        edgeCount blockStart hbinary old h newEdge).mp hread
      simpa only [← heq] using hold
    · simp [rightEqualitySurvivingPort, h] at hread
  · intro hold
    apply List.mem_filterMap.mpr
    refine ⟨(rightEqualityOldSurvivor edgeCount
      blockStart hbinary newEdge).val, hold, ?_⟩
    have hproperty := (rightEqualityOldSurvivor edgeCount
      blockStart hbinary newEdge).property
    simp only [rightEqualitySurvivingPort,
      dite_eq_left hproperty]
    change some ((rightEqualitySurvivorEdgeEquiv edgeCount
      blockStart hbinary).symm
        ((rightEqualitySurvivorEdgeEquiv edgeCount
          blockStart hbinary) newEdge)) = some newEdge
    simp

/-- Self-equality erasure preserves complete once-per-edge incidence
on the variable shore. The source's selected edges may occur twice on
the same variable row but are physically distinct IDs. -/
theorem rightEqualityPhysicalSelfEraseCode_leftIncidence
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin (base.edgeCount - 2)) :
    (sidePorts (rightEqualityPhysicalSelfEraseCode base blockStart
      hbinary selected).left).count edge = 1 := by
  rw [rightEqualityPhysicalSelfEraseCode_leftPorts]
  exact rightEqualitySurvivingPorts_count_one
    base.edgeCount blockStart hbinary (sidePorts base.left) hleft edge

/-- Erasing a row whose ports all map to `none` does not change the
filtered flattened port word. -/
theorem sidePorts_eraseIdx_filterMap_of_selectedEmpty
    {e f : ℕ} (rows : List (Row e))
    (selected : Fin rows.length)
    (rename : Fin e → Option (Fin f))
    (hempty : ((rows.get selected).ports).filterMap rename = []) :
    ((sidePorts (rows.eraseIdx selected.val)).filterMap rename) =
      (sidePorts rows).filterMap rename := by
  have hsplit : rows =
      rows.take selected.val ++ [rows.get selected] ++
        rows.drop (selected.val + 1) := by
    calc
      rows = rows.take selected.val ++ rows.drop selected.val := by
        exact (List.take_append_drop selected.val rows).symm
      _ = rows.take selected.val ++ [rows.get selected] ++
          rows.drop (selected.val + 1) := by
        rw [List.drop_eq_getElem_cons selected.isLt]
        simp
  conv_rhs => rw [hsplit]
  simp only [List.eraseIdx_eq_take_drop_succ,
    sidePorts, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.filterMap_append]
  rw [hempty]
  simp

/-- The surviving right rows still contain every new incidence edge
exactly once, provided the erased row consists of the two selected
physical edges. -/
theorem rightEqualityPhysicalSpliceCode_rightIncidence
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hempty : ((base.right.get selected).ports).filterMap
      (rightEqualitySurvivingPort base.edgeCount blockStart hbinary) = [])
    (edge : Fin (base.edgeCount - 2)) :
    (sidePorts (rightEqualityPhysicalSpliceCode base blockStart
      hbinary selected first second).right).count edge = 1 := by
  rw [rightEqualityPhysicalSpliceCode_rightPorts]
  rw [sidePorts_eraseIdx_filterMap_of_selectedEmpty
    base.right selected _ hempty]
  exact rightEqualitySurvivingPorts_count_one
    base.edgeCount blockStart hbinary (sidePorts base.right) hright edge

/-- The self-equality code uses the same right rows as the distinct
fusion code, so the identical once-per-edge certificate applies. -/
theorem rightEqualityPhysicalSelfEraseCode_rightIncidence
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hempty : ((base.right.get selected).ports).filterMap
      (rightEqualitySurvivingPort base.edgeCount blockStart hbinary) = [])
    (edge : Fin (base.edgeCount - 2)) :
    (sidePorts (rightEqualityPhysicalSelfEraseCode base blockStart
      hbinary selected).right).count edge = 1 := by
  change (sidePorts (rightEqualitySpliceRightRows base
    blockStart hbinary selected)).count edge = 1
  simp only [rightEqualitySpliceRightRows, sidePorts,
    List.flatMap_map, rightEqualitySurvivingRow,
    rightEqualitySurvivingPorts]
  rw [← List.filterMap_flatMap]
  change ((sidePorts (base.right.eraseIdx selected.val)).filterMap
    (rightEqualitySurvivingPort base.edgeCount blockStart hbinary)).count edge = 1
  rw [sidePorts_eraseIdx_filterMap_of_selectedEmpty
    base.right selected _ hempty]
  exact rightEqualitySurvivingPorts_count_one
    base.edgeCount blockStart hbinary (sidePorts base.right) hright edge

/-- A literal selected right-major binary row contains only the two
removed physical edges, hence disappears under the survivor filter. -/
theorem rightEquality_selectedRightRow_filterMap_empty
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hports : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1]) :
    ((base.right.get selected).ports).filterMap
      (rightEqualitySurvivingPort base.edgeCount blockStart hbinary) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro edge hmem
  have hval : edge.val ∈ [blockStart, blockStart + 1] := by
    rw [← hports]
    exact List.mem_map_of_mem hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hval
  rcases hval with hfirst | hsecond
  · simp [rightEqualitySurvivingPort, hfirst]
  · simp [rightEqualitySurvivingPort, hsecond]

end SymPlGH.Bridge
