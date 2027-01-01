module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySpliceLabels

/-!
# Ordered right-major edge IDs after EQ₂ deletion

The old right-port word is `range E`. Deleting its contiguous selected
pair at `p,p+1` and shifting later IDs by two yields exactly
`range (E-2)`. This is an ordered identity, stronger than incidence
coverage and required by the standard physical rotation checker.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The numeric action of deleting a two-position block in a
right-major port word. -/
def rightEqualitySurvivorNat (blockStart old : ℕ) : Option ℕ :=
  if old < blockStart then some old
  else if old = blockStart ∨ old = blockStart + 1 then none
  else some (old - 2)

private theorem rightEqualitySurvivorNat_before
    (blockStart old : ℕ) (h : old < blockStart) :
    rightEqualitySurvivorNat blockStart old = some old := by
  simp [rightEqualitySurvivorNat, h]

private theorem rightEqualitySurvivorNat_selected
    (blockStart : ℕ) :
    rightEqualitySurvivorNat blockStart blockStart = none ∧
    rightEqualitySurvivorNat blockStart (blockStart + 1) = none := by
  constructor <;> simp [rightEqualitySurvivorNat]

private theorem rightEqualitySurvivorNat_after
    (blockStart offset : ℕ) :
    rightEqualitySurvivorNat blockStart
      (blockStart + 2 + offset) = some (blockStart + offset) := by
  unfold rightEqualitySurvivorNat
  have hfirst : ¬blockStart + 2 + offset < blockStart := by omega
  have hselected : ¬(blockStart + 2 + offset = blockStart ∨
      blockStart + 2 + offset = blockStart + 1) := by omega
  simp only [ite_eq_right hfirst, ite_eq_right hselected]
  congr 1
  omega

/-- A two-position deletion maps a complete old numeric range to the
complete new numeric range, preserving every surviving order. -/
theorem rightEqualitySurvivorNat_filterMap_range
    (blockStart tail : ℕ) :
    (List.range (blockStart + 2 + tail)).filterMap
      (rightEqualitySurvivorNat blockStart) =
        List.range (blockStart + tail) := by
  rw [List.range_add]
  -- The first `range_add` split is at the complete selected block.
  rw [List.range_add (n := blockStart) (m := 2)]
  simp only [List.filterMap_append]
  have hbefore :
      (List.range blockStart).filterMap
        (rightEqualitySurvivorNat blockStart) =
        List.range blockStart := by
    have h :=
      (List.filterMap_eq_map_iff_forall_eq_some
        (f := rightEqualitySurvivorNat blockStart)
        (g := id) (l := List.range blockStart)).2
        (by
          intro old hold
          exact rightEqualitySurvivorNat_before blockStart old
            (List.mem_range.mp hold))
    simpa only [List.map_id] using h
  rw [hbefore]
  have hselected :
      ((List.range 2).map (blockStart + ·)).filterMap
        (rightEqualitySurvivorNat blockStart) = [] := by
    simp [List.range_succ, rightEqualitySurvivorNat_selected]
  rw [hselected]
  have htail :
      ((List.range tail).map (blockStart + 2 + ·)).filterMap
        (rightEqualitySurvivorNat blockStart) =
        (List.range tail).map (blockStart + ·) := by
    simp only [List.filterMap_map]
    apply (List.filterMap_eq_map_iff_forall_eq_some).2
    intro old hold
    exact rightEqualitySurvivorNat_after blockStart old
  rw [htail]
  simp [List.range_add]

/-- Forgetting the `Fin` proof in the physical edge filter gives the
literal numeric two-position deletion map. -/
theorem rightEqualitySurvivingPort_val
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (old : Fin edgeCount) :
    (rightEqualitySurvivingPort edgeCount blockStart hbinary old).map
      Fin.val = rightEqualitySurvivorNat blockStart old.val := by
  by_cases hselected : old.val = blockStart ∨
      old.val = blockStart + 1
  · rcases hselected with hfirst | hsecond
    · simp [rightEqualitySurvivingPort, rightEqualitySurvivorNat,
        hfirst]
    · simp [rightEqualitySurvivingPort, rightEqualitySurvivorNat,
        hsecond]
  · have hsurvive : old.val ≠ blockStart ∧
        old.val ≠ blockStart + 1 := by tauto
    by_cases hbefore : old.val < blockStart
    · simp [rightEqualitySurvivingPort, rightEqualitySurvivorNat,
        hsurvive, hbefore, rightEqualityNewEdge]
    · have hafter : blockStart + 2 ≤ old.val := by omega
      simp [rightEqualitySurvivingPort, rightEqualitySurvivorNat,
        hsurvive, hbefore, rightEqualityNewEdge]

/-- The ordered physical survivor word has the numeric deletion map
after erasing the proof carried by each edge ID. -/
theorem rightEqualitySurvivingPorts_val
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) :
    (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).map
      Fin.val =
    (ports.map Fin.val).filterMap (rightEqualitySurvivorNat blockStart) := by
  simp only [rightEqualitySurvivingPorts,
    List.map_filterMap, List.filterMap_map]
  congr 1
  funext old
  exact rightEqualitySurvivingPort_val edgeCount blockStart hbinary old

/-- The canonical old edge uses the same two-position shift as the
numeric scope-occurrence splice. -/
theorem rightEqualityOldSurvivor_val
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (edge : Fin (edgeCount - 2)) :
    ((rightEqualityOldSurvivor edgeCount blockStart hbinary edge).val).val =
      if edge.val < blockStart then edge.val else edge.val + 2 := by
  rfl

/-- Deleting a selected two-port right row from a right-major physical
code leaves the right shore in exact right-major order. -/
theorem rightEqualityPhysicalSpliceCode_rightMajor
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hempty : ((base.right.get selected).ports).filterMap
      (rightEqualitySurvivingPort base.edgeCount blockStart hbinary) = []) :
    (sidePorts (rightEqualityPhysicalSpliceCode base blockStart
      hbinary selected first second).right).map Fin.val =
      List.range (base.edgeCount - 2) := by
  let tail := base.edgeCount - (blockStart + 2)
  have hsize : base.edgeCount = blockStart + 2 + tail := by
    dsimp [tail]
    omega
  rw [rightEqualityPhysicalSpliceCode_rightPorts]
  rw [sidePorts_eraseIdx_filterMap_of_selectedEmpty
    base.right selected _ hempty]
  change (rightEqualitySurvivingPorts base.edgeCount blockStart
    hbinary (sidePorts base.right)).map Fin.val = _
  rw [rightEqualitySurvivingPorts_val, hword, hsize,
    rightEqualitySurvivorNat_filterMap_range]
  congr 1
  dsimp [tail]
  omega

/-- Both actual source branches retain the literal right-major word.
In particular the selected right row vanishes without changing the
relative order of any other constraint port. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_rightMajor
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    (sidePorts (input.spliceEqualityCode P language
      selected first second hscope).right).map Fin.val =
      List.range (input.spliceEqualityCode P language
        selected first second hscope).edgeCount := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  change (sidePorts (rightEqualityPhysicalSpliceCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope) row
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩).right).map Fin.val =
      List.range (raw.edgeCount - 2)
  apply rightEqualityPhysicalSpliceCode_rightMajor
  · simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using
      input.source_right_port_word P language
  · exact input.selectedEquality_rightFilterEmpty P language
      selected first second hscope

/-- The self-erase code is right-major. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_rightMajor
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) :
    (sidePorts (input.selfEraseEqualityCode P language
      selected vertex hscope).right).map Fin.val =
      List.range (input.selfEraseEqualityCode P language
        selected vertex hscope).edgeCount := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let left : Fin raw.left.length :=
    ⟨vertex.val, by rw [(input.rowCounts P language).1]; exact vertex.isLt⟩
  change (sidePorts (rightEqualityPhysicalSelfEraseCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row).right).map Fin.val =
      List.range (raw.edgeCount - 2)
  change (sidePorts (rightEqualityPhysicalSpliceCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row left left).right).map Fin.val = _
  apply rightEqualityPhysicalSpliceCode_rightMajor
  · simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using
      input.source_right_port_word P language
  · exact input.selectedEquality_rightFilterEmpty P language
      selected vertex vertex hscope

end SymPlGH.Bridge
