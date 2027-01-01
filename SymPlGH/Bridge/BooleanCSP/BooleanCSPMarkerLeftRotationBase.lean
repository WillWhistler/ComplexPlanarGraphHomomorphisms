module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationTarget

/-!
# Canonical left rotation in the numbered CSP incidence base

The ordered base variable row uses its supplied local occurrence
enumeration. Its nonlast darts advance to the next occurrence, and
its last dart wraps to the first occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- The base canonical map advances a nonlast variable port to the
next old occurrence in its supplied local order. -/
theorem BooleanCSPIncidenceCodeOrder.baseLeftRotation_nextOld
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.variableArity problem row))
    (hnext : port.val + 1 < numbering.variableArity problem row) :
    let raw := numbering.rawCode problem
    let base := toMapCode raw
      (canonicalRotation raw
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    ((markerMapNumericTables base).1)[2 *
      (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm port).1).val]? =
      some (2 * (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm
            ⟨port.val + 1, hnext⟩).1).val) := by
  let raw := numbering.rawCode problem
  let rotation := canonicalRotation raw
    (numbering.leftIncidence problem)
    (numbering.rightIncidence problem)
  let rowIndex : Fin raw.left.length :=
    ⟨row.val, by simp [raw, BooleanCSPIncidenceCodeOrder.rawCode]⟩
  have hrowlen : (raw.left.get rowIndex).ports.length =
      numbering.variableArity problem row := by
    simp [raw, rowIndex, BooleanCSPIncidenceCodeOrder.rawCode]
  let basePort : Fin (raw.left.get rowIndex).ports.length :=
    Fin.cast hrowlen.symm port
  have h := markerMapNumericTables_toMapCode_left_port raw rotation
    (numbering.canonical_rotation_matches problem) rowIndex basePort
  have hcurrent : (raw.left.get rowIndex).ports.get basePort =
      numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm port).1 := by
    simp [raw, rowIndex, basePort, Fin.cast,
      BooleanCSPIncidenceCodeOrder.rawCode]
  have hsuccessor : (raw.left.get rowIndex).nextPort basePort =
      numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm
            ⟨port.val + 1, hnext⟩).1 := by
    simp [raw, rowIndex, basePort, Fin.cast,
      BooleanCSPIncidenceCodeOrder.rawCode, Row.nextPort,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hcurrent, hsuccessor] at h
  exact h

/-- At a nonempty variable row, the base canonical rotation wraps
from its final occurrence to the first occurrence. -/
theorem BooleanCSPIncidenceCodeOrder.baseLeftRotation_lastOld
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < numbering.variableArity problem row) :
    let raw := numbering.rawCode problem
    let base := toMapCode raw
      (canonicalRotation raw
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    ((markerMapNumericTables base).1)[numbering.markerAnchorNat problem
      (numbering.variableIndex.symm row) hpositive]? =
      some (2 * (numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm
            ⟨0, hpositive⟩).1).val) := by
  let raw := numbering.rawCode problem
  let rotation := canonicalRotation raw
    (numbering.leftIncidence problem)
    (numbering.rightIncidence problem)
  let rowIndex : Fin raw.left.length :=
    ⟨row.val, by simp [raw, BooleanCSPIncidenceCodeOrder.rawCode]⟩
  have hrowlen : (raw.left.get rowIndex).ports.length =
      numbering.variableArity problem row := by
    simp [raw, rowIndex, BooleanCSPIncidenceCodeOrder.rawCode]
  let last : Fin (numbering.variableArity problem row) :=
    ⟨numbering.variableArity problem row - 1, by omega⟩
  let basePort : Fin (raw.left.get rowIndex).ports.length :=
    Fin.cast hrowlen.symm last
  have h := markerMapNumericTables_toMapCode_left_port raw rotation
    (numbering.canonical_rotation_matches problem) rowIndex basePort
  have hcurrent : 2 * ((raw.left.get rowIndex).ports.get basePort).val =
      numbering.markerAnchorNat problem
        (numbering.variableIndex.symm row) hpositive := by
    simp [raw, rowIndex, basePort, last,
      BooleanCSPIncidenceCodeOrder.rawCode,
      BooleanCSPIncidenceCodeOrder.markerAnchorNat,
      BooleanCSPIncidenceCodeOrder.lastOccurrenceEdge]
    rfl
  have hsuccessor : (raw.left.get rowIndex).nextPort basePort =
      numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm
            ⟨0, hpositive⟩).1 := by
    simp [raw, rowIndex, basePort, last,
      BooleanCSPIncidenceCodeOrder.rawCode, Row.nextPort]
    have hmod : (numbering.variableArity problem row - 1 + 1) %
        numbering.variableArity problem row = 0 := by
      have hsub : numbering.variableArity problem row - 1 + 1 =
          numbering.variableArity problem row := by omega
      rw [hsub, Nat.mod_self]
    simp only [hmod]
    rfl
  rw [hcurrent, hsuccessor] at h
  exact h

end SymPlGH.Bridge
