module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafPairing
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotationComparison

/-!
# Right-dart rotation of selected exceptional unary leaves

The old right rows retain their ordered ports; appended singleton
rows have fixed-point right rotation. This is independent of which
source constraints were selected.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The selected code has the generic marker schedule's right-port
model, for any list of selected old edges. -/
theorem caiFuMixedSelectedLeafCode_rightPorts_model
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ) :
    (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).toNumeric.2.2.map Prod.snd =
      (markerRightPortModel base
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length).2.2.map Prod.snd := by
  simp [caiFuMixedSelectedLeafCode, markerRightPortModel,
    RawCode.toNumeric, Row.toNumeric,
    caiFuCor76PowerLeafOldRightRow,
    caiFuCor76PowerOldEdge,
    caiFuCor76PowerNewEdge,
    List.map_append, List.map_map,
    List.map_ofFn, Function.comp_def]

/-- Every old right-dart successor is exactly preserved. -/
theorem caiFuMixedSelectedLeafCode_oldRight
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin base.edgeCount) :
    numericRawRotationAtSide true
      (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).toNumeric edge.val =
    numericRawRotationAtSide true base.toNumeric edge.val := by
  calc
    _ = numericRawRotationAtSide true
          (markerRightPortModel base
            (caiFuMixedSelectedLeafSites code base
              exceptionalLabel).length) edge.val :=
      numericRawRotationAtRight_congr_ports
        _ _ (caiFuMixedSelectedLeafCode_rightPorts_model
          code base exceptionalLabel) edge.val
    _ = _ := markerRightPortModel_oldRight base hright
      (caiFuMixedSelectedLeafSites code base
        exceptionalLabel).length edge

/-- Each appended unary right dart is a singleton orbit. -/
theorem caiFuMixedSelectedLeafCode_newRight
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (index : Fin (caiFuMixedSelectedLeafSites code base
      exceptionalLabel).length) :
    numericRawRotationAtSide true
      (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).toNumeric
        (base.edgeCount + index.val) =
      2 * (base.edgeCount + index.val) + 1 := by
  calc
    _ = numericRawRotationAtSide true
          (markerRightPortModel base
            (caiFuMixedSelectedLeafSites code base
              exceptionalLabel).length)
            (base.edgeCount + index.val) :=
      numericRawRotationAtRight_congr_ports
        _ _ (caiFuMixedSelectedLeafCode_rightPorts_model
          code base exceptionalLabel) (base.edgeCount + index.val)
    _ = _ := markerRightPortModel_newRight base
      (caiFuMixedSelectedLeafSites code base
        exceptionalLabel).length index

private theorem cai_fu_mixed_selected_controls_even
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ) :
    MarkerControlsEven
      (List.ofFn fun index : Fin
          (caiFuMixedSelectedLeafSites code base
            exceptionalLabel).length =>
        (true, 2 * (caiFuMixedSelectedLeafSites code base
          exceptionalLabel)[index.val].val)) := by
  intro control hmem
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
  right
  exact ⟨(caiFuMixedSelectedLeafSites code base
    exceptionalLabel)[index.val].val, rfl⟩

/-- The numeric marker fold has exactly the selected surgery tables. -/
theorem cai_fu_mixed_selected_leaf_fold_tables
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    stateAfter markerLeafNumericThreadStep.run
        (markerMapNumericTables
          (caiFuCor76BaseMap base hleft hright))
        (List.ofFn fun index : Fin
            (caiFuMixedSelectedLeafSites code base
              exceptionalLabel).length =>
          (true, 2 * (caiFuMixedSelectedLeafSites code base
            exceptionalLabel)[index.val].val)) =
      markerMapNumericTables
        ((caiFuSelectedLeafSchedule base
          (caiFuMixedSelectedLeafSites code base
            exceptionalLabel)).build
          (caiFuMixedSelectedLeafSites code base
            exceptionalLabel).length
          (caiFuCor76BaseMap base hleft hright)) := by
  rw [← caiFuSelectedLeafSchedule_controls base
    (caiFuMixedSelectedLeafSites code base exceptionalLabel)
    (caiFuCor76BaseMap base hleft hright) rfl]
  exact markerLeafScheduleControls_numericFold_correct
    (caiFuSelectedLeafSchedule base
      (caiFuMixedSelectedLeafSites code base exceptionalLabel))
    (caiFuCor76BaseMap base hleft hright)
    ((isPlane_iff_canonicalMapIsPlanar_of_incidence
      base hleft hright).mp hplane)
    (caiFuMixedSelectedLeafSites code base exceptionalLabel).length

/-- At old right darts, the explicit code and planar schedule agree. -/
theorem caiFuMixedSelectedLeafRightRotation_old
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1)
    (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).1[2 * edge.val + 1]? =
    (markerMapNumericTables
      ((caiFuSelectedLeafSchedule base
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel)).build
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val + 1]? := by
  let target := caiFuMixedSelectedLeafCode code base exceptionalLabel
  let oldEdge : Fin target.edgeCount :=
    ⟨edge.val, by
      have hbound := edge.isLt
      change edge.val < base.edgeCount +
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length
      omega⟩
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target htargetLeft htargetRight)
    htargetRight
    (canonicalRotation_matches target htargetLeft htargetRight)
    oldEdge
  have hbase := markerMapNumericTables_toMapCode_right base
    (canonicalRotation base hleft hright) hright
    (canonicalRotation_matches base hleft hright) edge
  let controls := List.ofFn fun index : Fin
      (caiFuMixedSelectedLeafSites code base exceptionalLabel).length =>
    (true, 2 * (caiFuMixedSelectedLeafSites code base
      exceptionalLabel)[index.val].val)
  have hschedule := markerLeafNumericFold_oldRight
    (markerMapNumericTables (caiFuCor76BaseMap base hleft hright))
    controls (cai_fu_mixed_selected_controls_even
      code base exceptionalLabel)
    edge.val (by simp [markerMapNumericTables,
      caiFuCor76BaseMap]; omega)
  rw [cai_fu_mixed_selected_leaf_fold_tables
    code base exceptionalLabel hleft hright hplane] at hschedule
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
          edge.val) := htarget
    _ = some (numericRawRotationAtSide true base.toNumeric
          edge.val) := congrArg some
      (caiFuMixedSelectedLeafCode_oldRight
        code base exceptionalLabel hright edge)
    _ = (markerMapNumericTables
          (caiFuCor76BaseMap base hleft hright)).1[
            2 * edge.val + 1]? := hbase.symm
    _ = _ := hschedule.symm

/-- At every new unary right dart, the explicit code and schedule agree. -/
theorem caiFuMixedSelectedLeafRightRotation_new
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1)
    (index : Fin (caiFuMixedSelectedLeafSites code base
      exceptionalLabel).length) :
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).1[
          2 * (base.edgeCount + index.val) + 1]? =
    (markerMapNumericTables
      ((caiFuSelectedLeafSchedule base
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel)).build
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * (base.edgeCount + index.val) + 1]? := by
  let target := caiFuMixedSelectedLeafCode code base exceptionalLabel
  let newEdge : Fin target.edgeCount :=
    ⟨base.edgeCount + index.val, by
      change base.edgeCount + index.val < base.edgeCount +
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length
      omega⟩
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target htargetLeft htargetRight)
    htargetRight
    (canonicalRotation_matches target htargetLeft htargetRight)
    newEdge
  let controls := List.ofFn fun current : Fin
      (caiFuMixedSelectedLeafSites code base exceptionalLabel).length =>
    (true, 2 * (caiFuMixedSelectedLeafSites code base
      exceptionalLabel)[current.val].val)
  have hschedule := markerLeafNumericFold_newRightAt
    (markerMapNumericTables (caiFuCor76BaseMap base hleft hright))
    base.edgeCount
    (by simp [markerMapNumericTables,
      caiFuCor76BaseMap]; omega)
    controls (cai_fu_mixed_selected_controls_even
      code base exceptionalLabel)
    index.val (by simp [controls, index.isLt])
  rw [cai_fu_mixed_selected_leaf_fold_tables
    code base exceptionalLabel hleft hright hplane] at hschedule
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
          (base.edgeCount + index.val)) := htarget
    _ = some (2 * (base.edgeCount + index.val) + 1) :=
      congrArg some (caiFuMixedSelectedLeafCode_newRight
        code base exceptionalLabel index)
    _ = _ := hschedule.symm

/-- The entire odd-dart rotation table matches the selected schedule. -/
theorem caiFuMixedSelectedLeafRightRotation_all
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1)
    (edge : Fin (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).edgeCount) :
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).1[2 * edge.val + 1]? =
    (markerMapNumericTables
      ((caiFuSelectedLeafSchedule base
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel)).build
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val + 1]? := by
  by_cases hold : edge.val < base.edgeCount
  · let old : Fin base.edgeCount := ⟨edge.val, hold⟩
    exact caiFuMixedSelectedLeafRightRotation_old
      code base exceptionalLabel hleft hright hplane
      htargetLeft htargetRight old
  · let index : Fin (caiFuMixedSelectedLeafSites code base
        exceptionalLabel).length :=
      ⟨edge.val - base.edgeCount, by
        have hbound := edge.isLt
        change edge.val < base.edgeCount +
          (caiFuMixedSelectedLeafSites code base
            exceptionalLabel).length at hbound
        omega⟩
    have heq : base.edgeCount + index.val = edge.val := by
      change base.edgeCount + (edge.val - base.edgeCount) = edge.val
      omega
    simpa only [heq] using
      (caiFuMixedSelectedLeafRightRotation_new
        code base exceptionalLabel hleft hright hplane
        htargetLeft htargetRight index)

end SymPlGH.Bridge
