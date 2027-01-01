module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetLeftNext
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalPlanarBridge

/-!
# Canonical left rotation at numbered Boolean CSP target rows

The direct public target's rotation can be read at each ordered copy
row port, independently of its palette label. The row's old and new
successor formulas then identify the exact even-dart numeric entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- At a named copy-row port, the direct target map rotates to the
edge named by the next port in that literal row. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetLeftRotation_atRow
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.targetLeftRow
      problem palette resource row).ports.length) :
    ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
      2 * ((numbering.targetLeftRow problem palette resource row).ports.get
        port).val]? =
      some (2 * ((numbering.targetLeftRow problem palette resource row).nextPort
        port).val) := by
  let target := numbering.physicalTargetCode problem
    (numbering.copyPortOrder problem) palette resource
  let hwell := numbering.physical_target_well_formed problem
    (numbering.copyPortOrder problem) palette resource
  let rowIndex : Fin target.left.length :=
    ⟨row.val, by
      simp [target, BooleanCSPIncidenceCodeOrder.physicalTargetCode]⟩
  have h := markerMapNumericTables_toMapCode_left_port target
    (canonicalRotation target hwell.2.2.1 hwell.2.2.2)
    (canonicalRotation_matches target hwell.2.2.1 hwell.2.2.2)
    rowIndex port
  exact h

/-- In a nonempty copy row, the final old occurrence rotates to the
new marker edge in the literal public target. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetLeftRotation_lastOld
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < numbering.variableArity problem row) :
    ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
      numbering.markerAnchorNat problem
        (numbering.variableIndex.symm row) hpositive]? =
      some (2 * (Fintype.card (BooleanOccurrencePort problem) + row.val)) := by
  let last : Fin (numbering.variableArity problem row) :=
    ⟨numbering.variableArity problem row - 1, by omega⟩
  have h := numbering.physicalTargetLeftRotation_atRow
    problem palette resource row
    (numbering.targetOldPort problem palette resource row last)
  rw [numbering.targetLeftRow_old problem palette resource row last,
    numbering.targetLeftRow_nextLastOld problem palette resource row
      hpositive] at h
  have hanchor : numbering.markerAnchorNat problem
      (numbering.variableIndex.symm row) hpositive =
      2 * (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm last).1).val := rfl
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  rw [← hanchor] at h
  convert h using 1

/-- Before the last old occurrence, the target's left rotation
advances to the next old occurrence in the supplied local order. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetLeftRotation_nextOld
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.variableArity problem row))
    (hnext : port.val + 1 < numbering.variableArity problem row) :
    ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
      2 * (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm port).1).val]? =
      some (2 * (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm
            ⟨port.val + 1, hnext⟩).1).val) := by
  have h := numbering.physicalTargetLeftRotation_atRow
    problem palette resource row
    (numbering.targetOldPort problem palette resource row port)
  rw [numbering.targetLeftRow_old problem palette resource row port,
    numbering.targetLeftRow_nextOld problem palette resource row
      port hnext] at h
  simpa only [Fin.val_castAdd] using h

/-- At positive degree the target marker's near dart wraps to the
first old occurrence in its copy row. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetLeftRotation_markerPositive
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < numbering.variableArity problem row) :
    ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
      2 * (Fintype.card (BooleanOccurrencePort problem) + row.val)]? =
      some (2 * (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm
            ⟨0, hpositive⟩).1).val) := by
  have h := numbering.physicalTargetLeftRotation_atRow
    problem palette resource row
    (numbering.targetMarkerPort problem palette resource row)
  rw [numbering.targetLeftRow_marker problem palette resource row,
    numbering.targetLeftRow_nextMarker_positive problem palette resource
      row hpositive] at h
  simpa only [Fin.val_natAdd, Fin.val_castAdd] using h

/-- At degree zero the target marker's near dart is its own
rotation successor. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetLeftRotation_markerIsolated
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable))
    (hzero : numbering.variableArity problem row = 0) :
    ((markerMapNumericTables
      (numbering.physicalTargetMap problem
        (numbering.copyPortOrder problem) palette resource)).1)[
      2 * (Fintype.card (BooleanOccurrencePort problem) + row.val)]? =
      some (2 * (Fintype.card (BooleanOccurrencePort problem) +
        row.val)) := by
  have h := numbering.physicalTargetLeftRotation_atRow
    problem palette resource row
    (numbering.targetMarkerPort problem palette resource row)
  rw [numbering.targetLeftRow_marker problem palette resource row,
    numbering.targetLeftRow_nextMarker_isolated problem palette resource
      row hzero] at h
  simpa only [Fin.val_natAdd] using h

end SymPlGH.Bridge
