module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationBase
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotationComparison

/-!
# Left rotation comparison for the direct Boolean CSP marker target

The source incidence order fixes the copy-row order. We compare its
canonical target rotation with the marker-leaf surgery map at each
even physical dart, using the four row-successor cases.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- Every old occurrence edge belongs to one numbered variable row
and one local port of that row. -/
theorem BooleanCSPIncidenceCodeOrder.oldEdge_leftPosition
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem))) :
    let position := (numbering.leftPositionEquiv problem).symm edge
    numbering.occurrenceIndex
      ((numbering.localIndex
        (numbering.variableIndex.symm position.1)).symm
          position.2).1 = edge := by
  exact (numbering.leftPositionEquiv problem).apply_symm_apply edge

/-- At an old left dart, the target and scheduled marker maps have
the same rotation successor. -/
theorem BooleanCSPPlanarIncidenceInput.markerLeftRotation_old_eq
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (embedding.numbering.copyPortOrder problem) palette)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem))) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetMap problem
      (numbering.copyPortOrder problem) palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    ((markerMapNumericTables target).1)[2 * edge.val]? =
      ((markerMapNumericTables built).1)[2 * edge.val]? := by
  let numbering := embedding.numbering
  let position := (numbering.leftPositionEquiv problem).symm edge
  let row := position.1
  let port := position.2
  have hedge := numbering.oldEdge_leftPosition problem edge
  change numbering.occurrenceIndex
      ((numbering.localIndex
        (numbering.variableIndex.symm row)).symm port).1 = edge at hedge
  by_cases hnext : port.val + 1 < numbering.variableArity problem row
  · have htarget := numbering.physicalTargetLeftRotation_nextOld
      problem palette resource row port hnext
    have hbase := numbering.baseLeftRotation_nextOld
      problem row port hnext
    have hschedule := embedding.markerSchedule_nonlastOccurrence
      problem (numbering.variableIndex.symm row) port hnext
    change ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
          2 * edge.val]? = _
    rw [← hedge]
    exact htarget.trans (hbase.symm.trans hschedule.symm)
  · have hpositive : 0 < numbering.variableArity problem row := by
      have hbound := port.isLt
      change port.val < numbering.variableArity problem row at hbound
      omega
    have hlast : port =
        ⟨numbering.variableArity problem row - 1, by omega⟩ := by
      apply Fin.ext
      change port.val = numbering.variableArity problem row - 1
      have hbound := port.isLt
      change port.val < numbering.variableArity problem row at hbound
      change ¬ port.val + 1 < numbering.variableArity problem row at hnext
      omega
    have hlastEdge : edge = numbering.lastOccurrenceEdge problem
        (numbering.variableIndex.symm row) hpositive := by
      rw [← hedge, hlast]
      rfl
    have htarget := numbering.physicalTargetLeftRotation_lastOld
      problem palette resource row hpositive
    have hschedule := embedding.markerSchedule_selectedAnchor
      problem row hpositive
    change ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
          2 * edge.val]? = _
    rw [hlastEdge]
    change ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
          numbering.markerAnchorNat problem
            (numbering.variableIndex.symm row) hpositive]? = _
    have hnumeric :
        2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) =
        (toMapCode (numbering.rawCode problem)
          (canonicalRotation (numbering.rawCode problem)
            (numbering.leftIncidence problem)
            (numbering.rightIncidence problem))).dartCount +
          2 * row.val := by
      change 2 * (Fintype.card (BooleanOccurrencePort problem) +
        row.val) =
        Fintype.card (BooleanOccurrencePort problem) * 2 +
          2 * row.val
      omega
    rw [hnumeric] at htarget
    have hmain := htarget.trans hschedule.symm
    simpa only [BooleanCSPIncidenceCodeOrder.markerAnchorNat] using hmain

/-- At a new marker's left dart, the target and schedule rotations
agree for both nonempty and isolated variable rows. -/
theorem BooleanCSPPlanarIncidenceInput.markerLeftRotation_new_eq
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (embedding.numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable)) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetMap problem
      (numbering.copyPortOrder problem) palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    ((markerMapNumericTables target).1)[
      2 * (Fintype.card (BooleanOccurrencePort problem) + row.val)]? =
      ((markerMapNumericTables built).1)[
        2 * (Fintype.card (BooleanOccurrencePort problem) + row.val)]? := by
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  have hnumeric : base.dartCount + 2 * row.val =
      2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) := by
    change Fintype.card (BooleanOccurrencePort problem) * 2 +
      2 * row.val = _
    omega
  by_cases hpositive : 0 < numbering.variableArity problem row
  · have htarget := numbering.physicalTargetLeftRotation_markerPositive
      problem palette resource row hpositive
    have hbase := numbering.baseLeftRotation_lastOld
      problem row hpositive
    have hschedule := embedding.markerSchedule_newNear_positive
      problem row hpositive
    dsimp only at hbase hschedule
    rw [hnumeric] at hschedule
    exact htarget.trans (hbase.symm.trans hschedule.symm)
  · have hzero : numbering.variableArity problem row = 0 := by omega
    have htarget := numbering.physicalTargetLeftRotation_markerIsolated
      problem palette resource row hzero
    have hschedule := embedding.markerSchedule_newNear_isolated
      problem row hzero
    dsimp only at hschedule
    rw [hnumeric] at hschedule
    exact htarget.trans hschedule.symm

/-- The direct target and scheduled marker map have identical left
rotation entries at every even physical dart. -/
theorem BooleanCSPPlanarIncidenceInput.markerLeftRotation_all_eq
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (embedding.numbering.copyPortOrder problem) palette)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem) +
      Fintype.card problem.Variable)) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetMap problem
      (numbering.copyPortOrder problem) palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    ((markerMapNumericTables target).1)[2 * edge.val]? =
      ((markerMapNumericTables built).1)[2 * edge.val]? := by
  by_cases hold : edge.val <
      Fintype.card (BooleanOccurrencePort problem)
  · let old : Fin (Fintype.card (BooleanOccurrencePort problem)) :=
      ⟨edge.val, hold⟩
    exact embedding.markerLeftRotation_old_eq problem palette
      resource old
  · let row : Fin (Fintype.card problem.Variable) :=
      ⟨edge.val - Fintype.card (BooleanOccurrencePort problem), by
        have hbound := edge.isLt
        omega⟩
    have heq : Fintype.card (BooleanOccurrencePort problem) +
        row.val = edge.val := by
      change Fintype.card (BooleanOccurrencePort problem) +
        (edge.val - Fintype.card (BooleanOccurrencePort problem)) =
          edge.val
      omega
    simpa only [heq] using
      (embedding.markerLeftRotation_new_eq problem palette resource row)

end SymPlGH.Bridge
