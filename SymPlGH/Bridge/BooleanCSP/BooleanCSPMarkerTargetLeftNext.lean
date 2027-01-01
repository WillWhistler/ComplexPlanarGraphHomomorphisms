module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetRows

/-!
# Cyclic successor at the induced Boolean CSP copy row

The occurrence ports appear in the supplied local order, followed by
one marker port. The formulas below give its literal cyclic successor,
including degree zero and one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

variable {R : Type} [CommSemiring R]
variable (problem : WeightedInstance R 2)
variable (numbering : BooleanCSPIncidenceCodeOrder problem)
variable (palette : Palette R 2)
variable (resource : BooleanCSPDirectPaletteResource
  problem (numbering.copyPortOrder problem) palette)

/-- One variable's left row in the literal direct target. -/
noncomputable def BooleanCSPIncidenceCodeOrder.targetLeftRow
    (row : Fin (Fintype.card problem.Variable)) :
    Row (Fintype.card (BooleanOccurrencePort problem) +
      Fintype.card problem.Variable) :=
  ((numbering.physicalTargetCode problem
    (numbering.copyPortOrder problem) palette resource).left.get
      ⟨row.val, by
        simp [BooleanCSPIncidenceCodeOrder.physicalTargetCode]⟩)

/-- The target left row of a variable has one more port than the arity of the variable. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_ports_length
    (row : Fin (Fintype.card problem.Variable)) :
    (numbering.targetLeftRow problem palette resource row).ports.length =
      numbering.variableArity problem row + 1 := by
  simp [BooleanCSPIncidenceCodeOrder.targetLeftRow,
    BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    booleanLeftArity, BooleanCopySlot,
    BooleanCSPIncidenceCodeOrder.variableArity, add_comm]

/-- An old local port in the enlarged copy row. -/
def BooleanCSPIncidenceCodeOrder.targetOldPort
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.variableArity problem row)) :
    Fin (numbering.targetLeftRow problem palette resource row).ports.length :=
  ⟨port.val, by
    rw [numbering.targetLeftRow_ports_length problem palette resource]
    omega⟩

/-- The last port of that row is the marker edge. -/
def BooleanCSPIncidenceCodeOrder.targetMarkerPort
    (row : Fin (Fintype.card problem.Variable)) :
    Fin (numbering.targetLeftRow problem palette resource row).ports.length :=
  ⟨numbering.variableArity problem row, by
    rw [numbering.targetLeftRow_ports_length problem palette resource]
    omega⟩

/-- Old ports still name their exact occurrence edges. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_old
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.variableArity problem row)) :
    (numbering.targetLeftRow problem palette resource row).ports.get
        (numbering.targetOldPort problem palette resource row port) =
      Fin.castAdd (Fintype.card problem.Variable)
        (numbering.occurrenceIndex
          ((numbering.localIndex
            (numbering.variableIndex.symm row)).symm port).1) := by
  have h := numbering.physical_target_left_old_port
    problem palette resource row port
  simpa [BooleanCSPIncidenceCodeOrder.targetLeftRow,
    BooleanCSPIncidenceCodeOrder.targetOldPort,
    BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    Fin.cast, finCongr] using h

/-- The appended final port names the corresponding marker edge. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_marker
    (row : Fin (Fintype.card problem.Variable)) :
    (numbering.targetLeftRow problem palette resource row).ports.get
        (numbering.targetMarkerPort problem palette resource row) =
      Fin.natAdd (Fintype.card (BooleanOccurrencePort problem)) row := by
  have h := numbering.physical_target_left_marker_port
    problem palette resource row
  simpa [BooleanCSPIncidenceCodeOrder.targetLeftRow,
    BooleanCSPIncidenceCodeOrder.targetMarkerPort,
    BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    BooleanCSPIncidenceCodeOrder.variableArity,
    Fin.cast, finCongr] using h

/-- Before the last old occurrence, the new row's cyclic successor
is the next old occurrence in the supplied local order. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_nextOld
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.variableArity problem row))
    (hnext : port.val + 1 < numbering.variableArity problem row) :
    (numbering.targetLeftRow problem palette resource row).nextPort
        (numbering.targetOldPort problem palette resource row port) =
      Fin.castAdd (Fintype.card problem.Variable)
        (numbering.occurrenceIndex
          ((numbering.localIndex
            (numbering.variableIndex.symm row)).symm
              ⟨port.val + 1, hnext⟩).1) := by
  let r := numbering.targetLeftRow problem palette resource row
  have hindex :
      (⟨((numbering.targetOldPort problem palette resource row port).val +
            1) % r.ports.length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt
            (numbering.targetOldPort problem palette resource row port).isLt)⟩ :
          Fin r.ports.length) =
        numbering.targetOldPort problem palette resource row
          ⟨port.val + 1, hnext⟩ := by
    apply Fin.ext
    change (port.val + 1) % r.ports.length = port.val + 1
    rw [numbering.targetLeftRow_ports_length problem palette resource]
    exact Nat.mod_eq_of_lt (by omega)
  change r.ports.get
    ⟨((numbering.targetOldPort problem palette resource row port).val +
        1) % r.ports.length,
      Nat.mod_lt _ (Nat.zero_lt_of_lt
        (numbering.targetOldPort problem palette resource row port).isLt)⟩ = _
  rw [hindex]
  exact numbering.targetLeftRow_old problem palette resource row
    ⟨port.val + 1, hnext⟩

/-- The successor of the final old occurrence is the new marker
edge. The degree-one case uses the same formula. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_nextLastOld
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < numbering.variableArity problem row) :
    (numbering.targetLeftRow problem palette resource row).nextPort
        (numbering.targetOldPort problem palette resource row
          ⟨numbering.variableArity problem row - 1, by omega⟩) =
      Fin.natAdd (Fintype.card (BooleanOccurrencePort problem)) row := by
  let r := numbering.targetLeftRow problem palette resource row
  let last : Fin (numbering.variableArity problem row) :=
    ⟨numbering.variableArity problem row - 1, by omega⟩
  have hindex :
      (⟨((numbering.targetOldPort problem palette resource row last).val +
            1) % r.ports.length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt
            (numbering.targetOldPort problem palette resource row last).isLt)⟩ :
          Fin r.ports.length) =
        numbering.targetMarkerPort problem palette resource row := by
    apply Fin.ext
    change (numbering.variableArity problem row - 1 + 1) %
        r.ports.length = numbering.variableArity problem row
    rw [numbering.targetLeftRow_ports_length problem palette resource]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  change r.ports.get
    ⟨((numbering.targetOldPort problem palette resource row last).val +
        1) % r.ports.length,
      Nat.mod_lt _ (Nat.zero_lt_of_lt
        (numbering.targetOldPort problem palette resource row last).isLt)⟩ = _
  rw [hindex]
  exact numbering.targetLeftRow_marker problem palette resource row

/-- The marker port wraps to port zero, whether that is an old
occurrence or, for an isolated variable, the marker itself. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_nextMarker_zeroPort
    (row : Fin (Fintype.card problem.Variable)) :
    (numbering.targetLeftRow problem palette resource row).nextPort
        (numbering.targetMarkerPort problem palette resource row) =
      (numbering.targetLeftRow problem palette resource row).ports.get
        ⟨0, by
          rw [numbering.targetLeftRow_ports_length problem palette resource]
          omega⟩ := by
  let r := numbering.targetLeftRow problem palette resource row
  have hindex :
      (⟨((numbering.targetMarkerPort problem palette resource row).val +
            1) % r.ports.length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt
            (numbering.targetMarkerPort problem palette resource row).isLt)⟩ :
          Fin r.ports.length) =
        ⟨0, by
          rw [numbering.targetLeftRow_ports_length problem palette resource]
          omega⟩ := by
    apply Fin.ext
    change (numbering.variableArity problem row + 1) %
        r.ports.length = 0
    rw [numbering.targetLeftRow_ports_length problem palette resource]
    exact Nat.mod_self _
  change r.ports.get
    ⟨((numbering.targetMarkerPort problem palette resource row).val +
        1) % r.ports.length,
      Nat.mod_lt _ (Nat.zero_lt_of_lt
        (numbering.targetMarkerPort problem palette resource row).isLt)⟩ =
      r.ports.get ⟨0, by
        rw [numbering.targetLeftRow_ports_length problem palette resource]
        omega⟩
  rw [hindex]

/-- At positive degree the marker closes the cycle onto the first
old occurrence. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_nextMarker_positive
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < numbering.variableArity problem row) :
    (numbering.targetLeftRow problem palette resource row).nextPort
        (numbering.targetMarkerPort problem palette resource row) =
      Fin.castAdd (Fintype.card problem.Variable)
        (numbering.occurrenceIndex
          ((numbering.localIndex
            (numbering.variableIndex.symm row)).symm
              ⟨0, hpositive⟩).1) := by
  rw [numbering.targetLeftRow_nextMarker_zeroPort
    problem palette resource row]
  have hindex :
      (⟨0, by
        rw [numbering.targetLeftRow_ports_length problem palette resource]
        omega⟩ :
        Fin (numbering.targetLeftRow problem palette resource row).ports.length) =
      numbering.targetOldPort problem palette resource row
        ⟨0, hpositive⟩ := Fin.ext rfl
  rw [hindex]
  exact numbering.targetLeftRow_old problem palette resource row
    ⟨0, hpositive⟩

/-- At degree zero, the marker is the only port and is fixed by the
left rotation. -/
theorem BooleanCSPIncidenceCodeOrder.targetLeftRow_nextMarker_isolated
    (row : Fin (Fintype.card problem.Variable))
    (hzero : numbering.variableArity problem row = 0) :
    (numbering.targetLeftRow problem palette resource row).nextPort
        (numbering.targetMarkerPort problem palette resource row) =
      Fin.natAdd (Fintype.card (BooleanOccurrencePort problem)) row := by
  rw [numbering.targetLeftRow_nextMarker_zeroPort
    problem palette resource row]
  have hindex :
      (⟨0, by
        rw [numbering.targetLeftRow_ports_length problem palette resource]
        omega⟩ :
        Fin (numbering.targetLeftRow problem palette resource row).ports.length) =
      numbering.targetMarkerPort problem palette resource row := by
    apply Fin.ext
    exact hzero.symm
  rw [hindex]
  exact numbering.targetLeftRow_marker problem palette resource row

end SymPlGH.Bridge
