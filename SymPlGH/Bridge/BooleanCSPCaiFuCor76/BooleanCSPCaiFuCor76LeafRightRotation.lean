module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafSchedule
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotationComparison

/-!
# Right-dart rotation under the Cai–Fu unary-leaf schedule

The source right rows retain their old ordered ports, and every new
right row is a singleton. The numeric right-rotation lookup therefore
agrees with the generic marker right-port model.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The explicit enlarged code has precisely the old right port rows
and one singleton for each leaf, ignoring dummy geometry labels. -/
theorem caiFuCor76LeafGeometryCode_rightPorts_model
    (base : RawCode) :
    (caiFuCor76LeafGeometryCode base).toNumeric.2.2.map Prod.snd =
      (markerRightPortModel base base.edgeCount).2.2.map Prod.snd := by
  simp [caiFuCor76LeafGeometryCode, caiFuCor76LeafCode,
    markerRightPortModel, RawCode.toNumeric, Row.toNumeric,
    caiFuCor76LeafOldRightRow, caiFuCor76OldEdge,
    caiFuCor76LeafEdge, List.map_append, List.map_map,
    List.map_ofFn, Function.comp_def]
  funext edge
  simp [Nat.add_comm]

/-- Every old right-dart successor of the explicit code is still the
source successor. -/
theorem caiFuCor76LeafGeometryCode_oldRight
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin base.edgeCount) :
    numericRawRotationAtSide true
      (caiFuCor76LeafGeometryCode base).toNumeric edge.val =
    numericRawRotationAtSide true base.toNumeric edge.val := by
  calc
    _ = numericRawRotationAtSide true
          (markerRightPortModel base base.edgeCount) edge.val :=
      numericRawRotationAtRight_congr_ports
        _ _ (caiFuCor76LeafGeometryCode_rightPorts_model base)
          edge.val
    _ = _ := markerRightPortModel_oldRight base hright
      base.edgeCount edge

/-- Every new right-dart successor is itself, as required of a unary
leaf. -/
theorem caiFuCor76LeafGeometryCode_newRight
    (base : RawCode) (edge : Fin base.edgeCount) :
    numericRawRotationAtSide true
      (caiFuCor76LeafGeometryCode base).toNumeric
        (base.edgeCount + edge.val) =
      2 * (base.edgeCount + edge.val) + 1 := by
  calc
    _ = numericRawRotationAtSide true
          (markerRightPortModel base base.edgeCount)
            (base.edgeCount + edge.val) :=
      numericRawRotationAtRight_congr_ports
        _ _ (caiFuCor76LeafGeometryCode_rightPorts_model base)
          (base.edgeCount + edge.val)
    _ = _ := markerRightPortModel_newRight base base.edgeCount edge

private theorem cai_fu_cor76_controls_even (base : RawCode) :
    MarkerControlsEven
      (List.ofFn fun edge : Fin base.edgeCount =>
        (true, 2 * edge.val)) := by
  intro control hmem
  obtain ⟨edge, rfl⟩ := List.mem_ofFn.mp hmem
  right
  exact ⟨edge.val, rfl⟩

/-- For a plane base code in which each edge occurs once on each side, folding the leaf thread step
    over the darts `(true, 2e)` turns the numeric tables of the base map into the numeric tables of
    the built leaf schedule. -/
theorem cai_fu_cor76_fold_tables
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    stateAfter markerLeafNumericThreadStep.run
        (markerMapNumericTables
          (caiFuCor76BaseMap base hleft hright))
        (List.ofFn fun edge : Fin base.edgeCount =>
          (true, 2 * edge.val)) =
      markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright)) := by
  rw [← caiFuCor76LeafSchedule_controls base
    (caiFuCor76BaseMap base hleft hright) rfl]
  exact markerLeafScheduleControls_numericFold_correct
    (caiFuCor76LeafSchedule base)
    (caiFuCor76BaseMap base hleft hright)
    ((isPlane_iff_canonicalMapIsPlanar_of_incidence
      base hleft hright).mp hplane) base.edgeCount

/-- Every old right dart has the same successor in the explicit
enlarged map and the certified leaf surgery map. -/
theorem caiFuCor76LeafRightRotation_old
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * edge.val + 1]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * edge.val + 1]? := by
  let target := caiFuCor76LeafGeometryCode base
  let targetLeft := caiFuCor76LeafCode_leftIncidence
    base (fun _ => 0) hleft
  let targetRight := caiFuCor76LeafCode_rightIncidence
    base (fun _ => 0) hright
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target targetLeft targetRight) targetRight
    (canonicalRotation_matches target targetLeft targetRight)
    (caiFuCor76OldEdge base edge)
  have hbase := markerMapNumericTables_toMapCode_right base
    (canonicalRotation base hleft hright) hright
    (canonicalRotation_matches base hleft hright) edge
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  have hschedule := markerLeafNumericFold_oldRight
    (markerMapNumericTables (caiFuCor76BaseMap base hleft hright))
    controls (cai_fu_cor76_controls_even base) edge.val
    (by simp [markerMapNumericTables, caiFuCor76BaseMap]; omega)
  rw [cai_fu_cor76_fold_tables base hleft hright hplane] at hschedule
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
        edge.val) := htarget
    _ = some (numericRawRotationAtSide true base.toNumeric
        edge.val) := congrArg some
      (caiFuCor76LeafGeometryCode_oldRight base hright edge)
    _ = (markerMapNumericTables
          (caiFuCor76BaseMap base hleft hright)).1[
            2 * edge.val + 1]? := hbase.symm
    _ = _ := hschedule.symm

/-- Each new unary right dart is a singleton in both the explicit
target code and the surgery map. -/
theorem caiFuCor76LeafRightRotation_new
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * (base.edgeCount + edge.val) + 1]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * (base.edgeCount + edge.val) + 1]? := by
  let target := caiFuCor76LeafGeometryCode base
  let targetLeft := caiFuCor76LeafCode_leftIncidence
    base (fun _ => 0) hleft
  let targetRight := caiFuCor76LeafCode_rightIncidence
    base (fun _ => 0) hright
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target targetLeft targetRight) targetRight
    (canonicalRotation_matches target targetLeft targetRight)
    (caiFuCor76LeafEdge base edge)
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  have hschedule := markerLeafNumericFold_newRightAt
    (markerMapNumericTables (caiFuCor76BaseMap base hleft hright))
    base.edgeCount
    (by simp [markerMapNumericTables, caiFuCor76BaseMap]; omega)
    controls (cai_fu_cor76_controls_even base)
    edge.val (by simp [controls, edge.isLt])
  rw [cai_fu_cor76_fold_tables base hleft hright hplane] at hschedule
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
        (base.edgeCount + edge.val)) := htarget
    _ = some (2 * (base.edgeCount + edge.val) + 1) :=
      congrArg some (caiFuCor76LeafGeometryCode_newRight base edge)
    _ = _ := hschedule.symm

/-- The entire odd-dart half of the explicit target rotation table
agrees with the planar leaf schedule. -/
theorem caiFuCor76LeafRightRotation_all
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (edge : Fin (caiFuCor76LeafGeometryCode base).edgeCount) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * edge.val + 1]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * edge.val + 1]? := by
  refine Fin.addCases (motive := fun current =>
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * current.val + 1]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * current.val + 1]?) ?_ ?_ edge
  · intro old
    exact caiFuCor76LeafRightRotation_old
      base hleft hright hplane old
  · intro old
    exact caiFuCor76LeafRightRotation_new
      base hleft hright hplane old

end SymPlGH.Bridge
