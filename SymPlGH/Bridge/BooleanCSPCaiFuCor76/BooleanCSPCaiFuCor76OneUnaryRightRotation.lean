module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafCode
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotationComparison

/-!
# Right-dart rotation of the repeated fourth-root unary leaves

The source right rows keep their ordered ports, and every appended
right row is unary. Repeating an old attachment site only changes the
left-shore cycle, so the generic marker fold already gives all right
successors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The explicit code has exactly the right-port model of a marker
schedule with one new edge for each requested site. -/
theorem caiFuCor76OneUnaryLeafCode_rightPorts_model
    (code : RawInstance) (base : RawCode) :
    (caiFuCor76OneUnaryLeafCode code base).toNumeric.2.2.map Prod.snd =
      (markerRightPortModel base
        (caiFuCor76OneUnaryLeafSites code base).length).2.2.map Prod.snd := by
  simp [caiFuCor76OneUnaryLeafCode, markerRightPortModel,
    RawCode.toNumeric, Row.toNumeric,
    caiFuCor76PowerLeafOldRightRow,
    caiFuCor76PowerOldEdge,
    caiFuCor76PowerNewEdge,
    List.map_append, List.map_map,
    List.map_ofFn, Function.comp_def]

/-- The old right-dart successor is unaffected by unary leaves. -/
theorem caiFuCor76OneUnaryLeafCode_oldRight
    (code : RawInstance) (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin base.edgeCount) :
    numericRawRotationAtSide true
      (caiFuCor76OneUnaryLeafCode code base).toNumeric edge.val =
    numericRawRotationAtSide true base.toNumeric edge.val := by
  calc
    _ = numericRawRotationAtSide true
          (markerRightPortModel base
            (caiFuCor76OneUnaryLeafSites code base).length)
            edge.val :=
      numericRawRotationAtRight_congr_ports
        _ _ (caiFuCor76OneUnaryLeafCode_rightPorts_model
          code base) edge.val
    _ = _ := markerRightPortModel_oldRight base hright
      (caiFuCor76OneUnaryLeafSites code base).length edge

/-- A new unary right dart is a singleton rotation orbit. -/
theorem caiFuCor76OneUnaryLeafCode_newRight
    (code : RawInstance) (base : RawCode)
    (index : Fin (caiFuCor76OneUnaryLeafSites code base).length) :
    numericRawRotationAtSide true
      (caiFuCor76OneUnaryLeafCode code base).toNumeric
        (base.edgeCount + index.val) =
      2 * (base.edgeCount + index.val) + 1 := by
  calc
    _ = numericRawRotationAtSide true
          (markerRightPortModel base
            (caiFuCor76OneUnaryLeafSites code base).length)
            (base.edgeCount + index.val) :=
      numericRawRotationAtRight_congr_ports
        _ _ (caiFuCor76OneUnaryLeafCode_rightPorts_model
          code base) (base.edgeCount + index.val)
    _ = _ := markerRightPortModel_newRight base
      (caiFuCor76OneUnaryLeafSites code base).length index

private theorem cai_fu_cor76_one_unary_controls_even
    (code : RawInstance) (base : RawCode) :
    MarkerControlsEven
      (List.ofFn fun index : Fin
          (caiFuCor76OneUnaryLeafSites code base).length =>
        (true,
          2 * (caiFuCor76OneUnaryLeafSites code base)[index.val].val)) := by
  intro control hmem
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
  right
  exact ⟨(caiFuCor76OneUnaryLeafSites code base)[index.val].val,
    rfl⟩

/-- For a plane base code with each edge used once on each side, threading the marker leaf step
    through the one-unary leaf sites turns the base marker map tables into those of the one-unary
    leaf schedule. -/
theorem cai_fu_cor76_one_unary_fold_tables
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    stateAfter markerLeafNumericThreadStep.run
        (markerMapNumericTables
          (caiFuCor76BaseMap base hleft hright))
        (List.ofFn fun index : Fin
            (caiFuCor76OneUnaryLeafSites code base).length =>
          (true,
            2 * (caiFuCor76OneUnaryLeafSites code base)[index.val].val)) =
      markerMapNumericTables
        ((caiFuCor76OneUnaryLeafSchedule code base).build
          (caiFuCor76OneUnaryLeafSites code base).length
          (caiFuCor76BaseMap base hleft hright)) := by
  rw [← caiFuCor76OneUnaryLeafSchedule_controls
    code base (caiFuCor76BaseMap base hleft hright) rfl]
  exact markerLeafScheduleControls_numericFold_correct
    (caiFuCor76OneUnaryLeafSchedule code base)
    (caiFuCor76BaseMap base hleft hright)
    ((isPlane_iff_canonicalMapIsPlanar_of_incidence
      base hleft hright).mp hplane)
    (caiFuCor76OneUnaryLeafSites code base).length

/-- Canonical map of the explicit repeated-leaf code. The incidence
proofs are supplied by the source recertification layer. -/
noncomputable def caiFuCor76OneUnaryTargetMap
    (code : RawInstance) (base : RawCode)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1) : MapCode :=
  let target := caiFuCor76OneUnaryLeafCode code base
  toMapCode target
    (canonicalRotation target htargetLeft htargetRight)

/-- The old right-dart successors of the explicit code and the
planar repeated-leaf surgery agree. -/
theorem caiFuCor76OneUnaryRightRotation_old
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[2 * edge.val + 1]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val + 1]? := by
  let target := caiFuCor76OneUnaryLeafCode code base
  let oldEdge : Fin target.edgeCount :=
    ⟨edge.val, by
      have hbound := edge.isLt
      change edge.val < base.edgeCount +
        (caiFuCor76OneUnaryLeafSites code base).length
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
      (caiFuCor76OneUnaryLeafSites code base).length =>
    (true,
      2 * (caiFuCor76OneUnaryLeafSites code base)[index.val].val)
  have hschedule := markerLeafNumericFold_oldRight
    (markerMapNumericTables (caiFuCor76BaseMap base hleft hright))
    controls (cai_fu_cor76_one_unary_controls_even code base)
    edge.val (by simp [markerMapNumericTables,
      caiFuCor76BaseMap]; omega)
  rw [cai_fu_cor76_one_unary_fold_tables
    code base hleft hright hplane] at hschedule
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
          edge.val) := htarget
    _ = some (numericRawRotationAtSide true base.toNumeric
          edge.val) := congrArg some
      (caiFuCor76OneUnaryLeafCode_oldRight
        code base hright edge)
    _ = (markerMapNumericTables
          (caiFuCor76BaseMap base hleft hright)).1[
            2 * edge.val + 1]? := hbase.symm
    _ = _ := hschedule.symm

/-- Every appended unary right dart is a singleton in the explicit
code and in the scheduled map. -/
theorem caiFuCor76OneUnaryRightRotation_new
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (index : Fin (caiFuCor76OneUnaryLeafSites code base).length) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[
          2 * (base.edgeCount + index.val) + 1]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * (base.edgeCount + index.val) + 1]? := by
  let target := caiFuCor76OneUnaryLeafCode code base
  let newEdge : Fin target.edgeCount :=
    ⟨base.edgeCount + index.val, by
      change base.edgeCount + index.val <
        base.edgeCount +
          (caiFuCor76OneUnaryLeafSites code base).length
      omega⟩
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target htargetLeft htargetRight)
    htargetRight
    (canonicalRotation_matches target htargetLeft htargetRight)
    newEdge
  let controls := List.ofFn fun current : Fin
      (caiFuCor76OneUnaryLeafSites code base).length =>
    (true,
      2 * (caiFuCor76OneUnaryLeafSites code base)[current.val].val)
  have hschedule := markerLeafNumericFold_newRightAt
    (markerMapNumericTables (caiFuCor76BaseMap base hleft hright))
    base.edgeCount
    (by simp [markerMapNumericTables,
      caiFuCor76BaseMap]; omega)
    controls (cai_fu_cor76_one_unary_controls_even code base)
    index.val (by simp [controls, index.isLt])
  rw [cai_fu_cor76_one_unary_fold_tables
    code base hleft hright hplane] at hschedule
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
          (base.edgeCount + index.val)) := htarget
    _ = some (2 * (base.edgeCount + index.val) + 1) :=
      congrArg some (caiFuCor76OneUnaryLeafCode_newRight
        code base index)
    _ = _ := hschedule.symm

/-- The entire odd-dart half of the explicit target rotation table
agrees with the repeated-leaf schedule. -/
theorem caiFuCor76OneUnaryRightRotation_all
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (edge : Fin (caiFuCor76OneUnaryLeafCode code base).edgeCount) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[2 * edge.val + 1]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val + 1]? := by
  by_cases hold : edge.val < base.edgeCount
  · let old : Fin base.edgeCount := ⟨edge.val, hold⟩
    exact caiFuCor76OneUnaryRightRotation_old
      code base hleft hright hplane
      htargetLeft htargetRight old
  · let index : Fin (caiFuCor76OneUnaryLeafSites code base).length :=
      ⟨edge.val - base.edgeCount, by
        have hbound := edge.isLt
        change edge.val < base.edgeCount +
          (caiFuCor76OneUnaryLeafSites code base).length at hbound
        omega⟩
    have heq : base.edgeCount + index.val = edge.val := by
      change base.edgeCount + (edge.val - base.edgeCount) = edge.val
      omega
    simpa only [heq] using
      (caiFuCor76OneUnaryRightRotation_new
        code base hleft hright hplane
        htargetLeft htargetRight index)

/-- The explicit enlarged code and the physical surgery have the
same number of darts. -/
theorem caiFuCor76OneUnaryTargetMap_dartCount
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1) :
    (caiFuCor76OneUnaryTargetMap code base
      htargetLeft htargetRight).dartCount =
    ((caiFuCor76OneUnaryLeafSchedule code base).build
      (caiFuCor76OneUnaryLeafSites code base).length
      (caiFuCor76BaseMap base hleft hright)).dartCount := by
  rw [(caiFuCor76OneUnaryLeafSchedule code base).build_dartCount]
  change (base.edgeCount +
      (caiFuCor76OneUnaryLeafSites code base).length) * 2 =
    base.edgeCount * 2 +
      2 * (caiFuCor76OneUnaryLeafSites code base).length
  omega

/-- Both maps pair the two darts belonging to each old or appended
edge. -/
theorem caiFuCor76OneUnaryTargetMap_pairingMatches
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).2 =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).2 := by
  let target := caiFuCor76OneUnaryLeafCode code base
  have htarget :
      (markerMapNumericTables
        (caiFuCor76OneUnaryTargetMap code base
          htargetLeft htargetRight)).2 =
      edgeFlipTable target.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode target
      (canonicalRotation target htargetLeft htargetRight)
      htargetLeft
    have hflip := numericRawPairingTable_eq_edgeFlipTable
      target htargetLeft
    exact hpair.symm.trans hflip
  have hbase :
      (markerMapNumericTables
        (caiFuCor76BaseMap base hleft hright)).2 =
      edgeFlipTable base.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode base
      (canonicalRotation base hleft hright) hleft
    have hflip := numericRawPairingTable_eq_edgeFlipTable
      base hleft
    exact hpair.symm.trans hflip
  have hbuilt := markerLeafSchedule_pairing_eq_edgeFlipTable
    (caiFuCor76OneUnaryLeafSchedule code base)
    (caiFuCor76BaseMap base hleft hright)
    (caiFuCor76OneUnaryLeafSites code base).length
    (by simpa [caiFuCor76BaseMap] using hbase)
    (by simp [caiFuCor76BaseMap]; omega)
  rw [htarget]
  simpa [target, caiFuCor76OneUnaryLeafCode,
    caiFuCor76BaseMap] using hbuilt.symm

end SymPlGH.Bridge
