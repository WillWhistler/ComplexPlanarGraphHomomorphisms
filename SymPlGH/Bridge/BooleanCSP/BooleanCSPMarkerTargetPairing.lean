module

public import SymPlGH.Bridge.MarkerLeafCanonicalPairing
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalPlanarBridge
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerSchedule

/-!
# Pairing half of the Boolean CSP marker-map comparison

The direct public target and the scheduled marker map number the
occurrence edges first and marker edges second. Thus their physical
pairing tables agree for every source incidence numbering and every
copy-port order. The rotation-table comparison is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- The target's canonical pairing is exactly the pairing produced by
the marker schedule. No planarity premise or copy-port alignment is
needed for this pairing-only statement. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetPairing_eq_markerSchedule
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) :
    (markerMapNumericTables
      (numbering.physicalTargetMap
        problem order palette resource)).2 =
    (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable)
        (toMapCode (numbering.rawCode problem)
          (canonicalRotation (numbering.rawCode problem)
            (numbering.leftIncidence problem)
            (numbering.rightIncidence problem))))).2 := by
  let raw := numbering.rawCode problem
  let rotation := canonicalRotation raw
    (numbering.leftIncidence problem)
    (numbering.rightIncidence problem)
  let base := toMapCode raw rotation
  let target := numbering.physicalTargetCode
    problem order palette resource
  have hbase :
      (markerMapNumericTables base).2 =
        edgeFlipTable raw.edgeCount := by
    have hphysical := numericRawPairingTable_eq_toMapCode raw
      rotation (numbering.leftIncidence problem)
    change numericRawPairingTable raw.toNumeric =
      (markerMapNumericTables base).2 at hphysical
    rw [numericRawPairingTable_eq_edgeFlipTable raw
      (numbering.leftIncidence problem)] at hphysical
    exact hphysical.symm
  have htarget :
      (markerMapNumericTables
        (numbering.physicalTargetMap
          problem order palette resource)).2 =
        edgeFlipTable target.edgeCount := by
    have hwell := numbering.physical_target_well_formed
      problem order palette resource
    have hphysical := numericRawPairingTable_eq_toMapCode target
      (canonicalRotation target hwell.2.2.1 hwell.2.2.2)
      hwell.2.2.1
    change numericRawPairingTable target.toNumeric =
      (markerMapNumericTables
        (numbering.physicalTargetMap
          problem order palette resource)).2 at hphysical
    rw [numericRawPairingTable_eq_edgeFlipTable target
      hwell.2.2.1] at hphysical
    exact hphysical.symm
  have hschedule :=
    markerLeafSchedule_pairing_eq_edgeFlipTable
      (numbering.markerSchedule problem) base
      (Fintype.card problem.Variable)
      (by
        change (markerMapNumericTables base).2 =
          edgeFlipTable (raw.edgeCount * 2 / 2)
        simpa using hbase)
      (by
        change raw.edgeCount * 2 =
          2 * (raw.edgeCount * 2 / 2)
        omega)
  change (markerMapNumericTables base).2 = _ at hbase
  change (markerMapNumericTables
    (numbering.markerSchedule problem |>.build
      (Fintype.card problem.Variable) base)).2 =
      edgeFlipTable (base.dartCount / 2 +
        Fintype.card problem.Variable) at hschedule
  rw [htarget, hschedule]
  change edgeFlipTable
      (Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable) =
    edgeFlipTable (raw.edgeCount * 2 / 2 +
      Fintype.card problem.Variable)
  change edgeFlipTable (raw.edgeCount +
      Fintype.card problem.Variable) =
    edgeFlipTable (raw.edgeCount * 2 / 2 +
      Fintype.card problem.Variable)
  congr 1
  omega

/-- Exact target-map equality is equivalent to the remaining
rotation-table equation: dart counts and pairings already agree. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetMap_eq_markerSchedule_iff_rotation
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) :
    let target := numbering.physicalTargetMap
      problem order palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    target = built ↔
      (markerMapNumericTables target).1 =
        (markerMapNumericTables built).1 := by
  dsimp only
  let target := numbering.physicalTargetMap
    problem order palette resource
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let built := (numbering.markerSchedule problem).build
    (Fintype.card problem.Variable) base
  have hcount : target.dartCount = built.dartCount := by
    change
      (Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable) * 2 =
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base).dartCount
    rw [MapCode.MarkerLeafSchedule.build_dartCount]
    change
      (Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable) * 2 =
      Fintype.card (BooleanOccurrencePort problem) * 2 +
        2 * Fintype.card problem.Variable
    omega
  have hpair :
      (markerMapNumericTables target).2 =
        (markerMapNumericTables built).2 :=
    numbering.physicalTargetPairing_eq_markerSchedule
      problem order palette resource
  constructor
  · intro heq
    rw [heq]
  · intro hrotation
    exact mapCode_eq_of_markerMapNumericTables target built
      hcount (Prod.ext hrotation hpair)

end SymPlGH.Bridge
