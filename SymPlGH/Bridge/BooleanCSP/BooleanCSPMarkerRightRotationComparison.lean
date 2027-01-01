module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightPortCongruence
public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect

/-!
# Right rotation of the direct Boolean CSP target and marker schedule

The literal public target's right row successors and the scheduled
marker map agree at every old and new right dart. The left rotation is
a separate equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- Reading the odd map dart is exactly the numeric right-side port
successor of the underlying ordered RawCode. -/
theorem toMapCode_rightRotation_numeric
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation)
    (edge : Fin code.edgeCount) :
    ((toMapCode code rotation).rotation
      ⟨2 * edge.val + 1, by
        change 2 * edge.val + 1 < code.edgeCount * 2
        omega⟩).val =
      numericRawRotationAtSide true code.toNumeric edge.val := by
  have hdart :
      (⟨2 * edge.val + 1, by
        omega⟩ :
        Fin (code.edgeCount * 2)) =
      dartEquiv code (edge, true) := by
    apply Fin.ext
    simp [dartEquiv_rank, dartRank, Nat.mul_comm]
  change (transportPerm (dartEquiv code) rotation
    (⟨2 * edge.val + 1, by omega⟩ :
      Fin (code.edgeCount * 2))).val = _
  rw [hdart]
  change (dartEquiv code
    (rotation ((dartEquiv code).symm (dartEquiv code (edge, true))))).val = _
  simp only [Equiv.symm_apply_apply]
  exact (numericRawRotationAtRight_eq_rotation
    code rotation hright hrotation edge).symm

/-- The same equality in the complete numeric table of the map. -/
theorem markerMapNumericTables_toMapCode_right
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation)
    (edge : Fin code.edgeCount) :
    (markerMapNumericTables
      (toMapCode code rotation)).1[2 * edge.val + 1]? =
        some (numericRawRotationAtSide true code.toNumeric edge.val) := by
  have hindex : 2 * edge.val + 1 <
      (toMapCode code rotation).dartCount := by
    change 2 * edge.val + 1 < code.edgeCount * 2
    omega
  rw [show (markerMapNumericTables
      (toMapCode code rotation)).1[2 * edge.val + 1]? =
        some ((toMapCode code rotation).rotation
          ⟨2 * edge.val + 1, hindex⟩).val from by
    have hindex' : 2 * edge.val + 1 < code.edgeCount * 2 := by
      omega
    simp [markerMapNumericTables, hindex']]
  exact congrArg some
    (toMapCode_rightRotation_numeric
      code rotation hright hrotation edge)

/-- At every old right dart, the canonical direct target and the
marker schedule have the same numeric rotation entry. -/
theorem BooleanCSPPlanarIncidenceInput.markerRightRotation_old_eq
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem))) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetCode problem order palette resource
    let hwell := numbering.physical_target_well_formed
      problem order palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    (markerMapNumericTables (toMapCode target
      (canonicalRotation target hwell.2.2.1 hwell.2.2.2))).1[
        2 * edge.val + 1]? =
    (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[2 * edge.val + 1]? := by
  dsimp only
  let numbering := embedding.numbering
  let target := numbering.physicalTargetCode problem order palette resource
  let hwell := numbering.physical_target_well_formed
    problem order palette resource
  let baseRaw := numbering.rawCode problem
  let base := toMapCode baseRaw
    (canonicalRotation baseRaw
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let newEdge : Fin target.edgeCount :=
    ⟨edge.val, by
      change edge.val < Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable
      omega⟩
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target hwell.2.2.1 hwell.2.2.2)
    hwell.2.2.2
    (canonicalRotation_matches target hwell.2.2.1 hwell.2.2.2)
    newEdge
  have hbase := markerMapNumericTables_toMapCode_right baseRaw
    (canonicalRotation baseRaw
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
    (numbering.rightIncidence problem)
    (numbering.canonical_rotation_matches problem) edge
  have hvalue := numbering.physicalTargetRightRotation_old
    problem order palette resource edge
  have hschedule := embedding.markerSchedule_oldRight problem edge
  change (markerMapNumericTables
      (toMapCode target
        (canonicalRotation target hwell.2.2.1 hwell.2.2.2))).1[
          2 * edge.val + 1]? = _
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric edge.val) :=
      htarget
    _ = some (numericRawRotationAtSide true baseRaw.toNumeric edge.val) :=
      congrArg some hvalue
    _ = (markerMapNumericTables base).1[2 * edge.val + 1]? :=
      hbase.symm
    _ = _ := hschedule.symm

/-- The new marker right dart is a fixed point in both canonical
target and scheduled maps, even for isolated variables. -/
theorem BooleanCSPPlanarIncidenceInput.markerRightRotation_new_eq
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette)
    (row : Fin (Fintype.card problem.Variable)) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetCode problem order palette resource
    let hwell := numbering.physical_target_well_formed
      problem order palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    (markerMapNumericTables (toMapCode target
      (canonicalRotation target hwell.2.2.1 hwell.2.2.2))).1[
        2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) + 1]? =
    (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[
          2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) + 1]? := by
  dsimp only
  let numbering := embedding.numbering
  let target := numbering.physicalTargetCode problem order palette resource
  let hwell := numbering.physical_target_well_formed
    problem order palette resource
  let newEdge : Fin target.edgeCount :=
    ⟨Fintype.card (BooleanOccurrencePort problem) + row.val, by
      change Fintype.card (BooleanOccurrencePort problem) + row.val <
        Fintype.card (BooleanOccurrencePort problem) +
          Fintype.card problem.Variable
      omega⟩
  have htarget := markerMapNumericTables_toMapCode_right target
    (canonicalRotation target hwell.2.2.1 hwell.2.2.2)
    hwell.2.2.2
    (canonicalRotation_matches target hwell.2.2.1 hwell.2.2.2)
    newEdge
  have hvalue := numbering.physicalTargetRightRotation_new
    problem order palette resource row
  have hschedule := embedding.markerSchedule_newRight problem row
  change (markerMapNumericTables
      (toMapCode target
        (canonicalRotation target hwell.2.2.1 hwell.2.2.2))).1[_]? = _
  calc
    _ = some (numericRawRotationAtSide true target.toNumeric
          (Fintype.card (BooleanOccurrencePort problem) + row.val)) :=
      htarget
    _ = some (2 * (Fintype.card (BooleanOccurrencePort problem) +
          row.val) + 1) := congrArg some hvalue
    _ = _ := hschedule.symm

/-- The complete right-dart half of the direct target and scheduled
marker-map rotation tables agrees, with no condition on occurrence
degrees or repeated variable names in constraint scopes. -/
theorem BooleanCSPPlanarIncidenceInput.markerRightRotation_all_eq
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem) +
      Fintype.card problem.Variable)) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetCode problem order palette resource
    let hwell := numbering.physical_target_well_formed
      problem order palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    (markerMapNumericTables (toMapCode target
      (canonicalRotation target hwell.2.2.1 hwell.2.2.2))).1[
        2 * edge.val + 1]? =
    (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[2 * edge.val + 1]? := by
  by_cases hold : edge.val <
      Fintype.card (BooleanOccurrencePort problem)
  · let old : Fin (Fintype.card (BooleanOccurrencePort problem)) :=
      ⟨edge.val, hold⟩
    exact embedding.markerRightRotation_old_eq problem order palette
      resource old
  · let row : Fin (Fintype.card problem.Variable) :=
      ⟨edge.val - Fintype.card (BooleanOccurrencePort problem), by
        have hbound := edge.isLt
        omega⟩
    have heq : Fintype.card (BooleanOccurrencePort problem) +
        row.val = edge.val := by
      change Fintype.card (BooleanOccurrencePort problem) +
        (edge.val - Fintype.card (BooleanOccurrencePort problem)) = edge.val
      omega
    simpa only [heq] using
      (embedding.markerRightRotation_new_eq
        problem order palette resource row)

end SymPlGH.Bridge
