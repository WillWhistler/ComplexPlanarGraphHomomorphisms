module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordOtherLeft

/-!
# Old ports of the two modified variable rows

An old port after the selected position shifts by one. Every old
port except the two named corners retains its cyclic successor.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

private theorem get_of_eq {α : Type} {left right : List α}
    (heq : left = right) (index : ℕ)
    (hleft : index < left.length) (hright : index < right.length) :
    left[index] = right[index] := by
  subst right
  rfl

private theorem inserted_old_value_map {e n : ℕ}
    (old : List (Fin e)) (lift : Fin e → Fin n)
    (new : Fin n) (i j : Fin old.length) :
    ((old.map lift).insertIdx (i.val + 1) new)[
      PairChordCyclicInsert.pos i.val j.val]'(by
        rw [List.length_insertIdx_of_le_length (by simp)]
        simp only [List.length_map, PairChordCyclicInsert.pos]
        split_ifs <;> omega) = lift old[j] := by
  have h := PairChordCyclicInsert.get_old_pos (old.map lift) new
    i.val j.val (by simp [i.isLt]) (by simp [j.isLt])
  simpa [List.length_map, List.getElem_map, List.get_eq_getElem] using h

private theorem inserted_old_next_map {e n : ℕ}
    (old : List (Fin e)) (lift : Fin e → Fin n)
    (new : Fin n) (i j : Fin old.length) (hneq : j ≠ i) :
    ((old.map lift).insertIdx (i.val + 1) new)[
      (PairChordCyclicInsert.pos i.val j.val + 1) %
        (old.length + 1)]'(by
          rw [List.length_insertIdx_of_le_length (by simp)]
          simp only [List.length_map]
          exact Nat.mod_lt _ (by omega)) =
      lift (old[(j.val + 1) % old.length]'(Nat.mod_lt _ (by
        have := j.isLt; omega))) := by
  have h := PairChordCyclicInsert.next_old (old.map lift) new
    i.val j.val (by simp [i.isLt]) (by simp [j.isLt])
  simp only [List.length_map] at h
  rw [ite_eq_right (Fin.val_ne_of_ne hneq)] at h
  simpa only [List.getElem_map] using h

/-- Position of an old port in the first modified row. -/
def PairChordSelectedRows.firstOldMapPort {base : RawCode}
    (sites : PairChordSelectedRows base)
    (port : Fin (base.left.get sites.firstRow).ports.length) :
    Fin (sites.rawCode.left.get sites.firstTargetRow).ports.length :=
  ⟨PairChordCyclicInsert.pos sites.firstPort.val port.val, by
    change PairChordCyclicInsert.pos sites.firstPort.val port.val <
      sites.firstTargetPorts.length
    rw [sites.firstTargetPorts_length]
    unfold PairChordCyclicInsert.pos
    split_ifs <;> omega⟩

/-- In the first target row, the map port of an old port of the first selected row carries the old
    edge of that port. -/
theorem PairChordSelectedRows.firstOldMapPort_current
    {base : RawCode} (sites : PairChordSelectedRows base)
    (port : Fin (base.left.get sites.firstRow).ports.length) :
    (sites.rawCode.left.get sites.firstTargetRow).ports.get
      (sites.firstOldMapPort port) =
    pairChordOldEdge base ((base.left.get sites.firstRow).ports.get port) := by
  let index := PairChordCyclicInsert.pos sites.firstPort.val port.val
  have hrow := sites.firstRow_ports
  change sites.firstTargetPorts = _ at hrow
  have htarget : index < sites.firstTargetPorts.length :=
    (sites.firstOldMapPort port).isLt
  have hinsertion : index <
      (((base.left.get sites.firstRow).ports.map (pairChordOldEdge base)).insertIdx
        (sites.firstPort.val + 1) (pairChordFirstEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simp only [List.length_map, index, PairChordCyclicInsert.pos]
    split_ifs <;> omega
  have hvalue := get_of_eq hrow index htarget (by
    simpa only [List.get_eq_getElem] using hinsertion)
  have hold := inserted_old_value_map (base.left.get sites.firstRow).ports
    (pairChordOldEdge base) (pairChordFirstEdge base) sites.firstPort port
  change sites.firstTargetPorts[index] = _
  calc
    sites.firstTargetPorts[index] =
        (((base.left.get sites.firstRow).ports.map (pairChordOldEdge base)).insertIdx
          (sites.firstPort.val + 1) (pairChordFirstEdge base))[index] := by
      simpa only [List.get_eq_getElem] using hvalue
    _ = pairChordOldEdge base ((base.left.get sites.firstRow).ports.get port) := by
      simpa [index, List.get_eq_getElem] using hold

/-- Old ports of the first selected row keep their successors. -/
theorem PairChordSelectedRows.firstOldMapPort_next
    {base : RawCode} (sites : PairChordSelectedRows base)
    (port : Fin (base.left.get sites.firstRow).ports.length)
    (hneq : port ≠ sites.firstPort) :
    (sites.rawCode.left.get sites.firstTargetRow).nextPort
      (sites.firstOldMapPort port) =
    pairChordOldEdge base ((base.left.get sites.firstRow).nextPort port) := by
  let index := (PairChordCyclicInsert.pos sites.firstPort.val port.val + 1) %
    sites.firstTargetPorts.length
  have hrow := sites.firstRow_ports
  change sites.firstTargetPorts = _ at hrow
  have htarget : index < sites.firstTargetPorts.length := by
    exact Nat.mod_lt _ (by rw [sites.firstTargetPorts_length]; omega)
  have hinsertion : index <
      (((base.left.get sites.firstRow).ports.map (pairChordOldEdge base)).insertIdx
        (sites.firstPort.val + 1) (pairChordFirstEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simpa only [List.length_map, ← sites.firstTargetPorts_length] using htarget
  have hvalue := get_of_eq hrow index htarget (by
    simpa only [List.get_eq_getElem] using hinsertion)
  have hold := inserted_old_next_map (base.left.get sites.firstRow).ports
    (pairChordOldEdge base) (pairChordFirstEdge base) sites.firstPort port hneq
  change sites.firstTargetPorts[index] = _
  calc
    sites.firstTargetPorts[index] =
        (((base.left.get sites.firstRow).ports.map (pairChordOldEdge base)).insertIdx
          (sites.firstPort.val + 1) (pairChordFirstEdge base))[index] := by
      simpa only [List.get_eq_getElem] using hvalue
    _ = pairChordOldEdge base ((base.left.get sites.firstRow).nextPort port) := by
      simpa [index, sites.firstTargetPorts_length,
        Row.nextPort, List.get_eq_getElem] using hold


/-- For matched rotations, at every port of the first selected row other than its anchor, the
    marker map rotation table of the pair-chord code agrees with that of the base code. -/
theorem PairChordSelectedRows.firstOldRotation_nonanchor
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (port : Fin (base.left.get sites.firstRow).ports.length)
    (hneq : port ≠ sites.firstPort) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.left.get sites.firstRow).ports.get port).val]? =
    (markerMapNumericTables (toMapCode base baseRotation)).1[
      2 * ((base.left.get sites.firstRow).ports.get port).val]? := by
  have htarget := markerMapNumericTables_toMapCode_left_port
    sites.rawCode targetRotation htargetRotation
    sites.firstTargetRow (sites.firstOldMapPort port)
  rw [sites.firstOldMapPort_current,
    sites.firstOldMapPort_next port hneq] at htarget
  have hbase := markerMapNumericTables_toMapCode_left_port
    base baseRotation hbaseRotation sites.firstRow port
  simpa [pairChordOldEdge] using htarget.trans hbase.symm

/-- Position of an old port in the second modified row. -/
def PairChordSelectedRows.secondOldMapPort {base : RawCode}
    (sites : PairChordSelectedRows base)
    (port : Fin (base.left.get sites.secondRow).ports.length) :
    Fin (sites.rawCode.left.get sites.secondTargetRow).ports.length :=
  ⟨PairChordCyclicInsert.pos sites.secondPort.val port.val, by
    change PairChordCyclicInsert.pos sites.secondPort.val port.val <
      sites.secondTargetPorts.length
    rw [sites.secondTargetPorts_length]
    unfold PairChordCyclicInsert.pos
    split_ifs <;> omega⟩

/-- In the second target row, the map port of an old port of the second selected row carries the
    old edge of that port. -/
theorem PairChordSelectedRows.secondOldMapPort_current
    {base : RawCode} (sites : PairChordSelectedRows base)
    (port : Fin (base.left.get sites.secondRow).ports.length) :
    (sites.rawCode.left.get sites.secondTargetRow).ports.get
      (sites.secondOldMapPort port) =
    pairChordOldEdge base ((base.left.get sites.secondRow).ports.get port) := by
  let index := PairChordCyclicInsert.pos sites.secondPort.val port.val
  have hrow := sites.secondRow_ports
  change sites.secondTargetPorts = _ at hrow
  have htarget : index < sites.secondTargetPorts.length :=
    (sites.secondOldMapPort port).isLt
  have hinsertion : index <
      (((base.left.get sites.secondRow).ports.map (pairChordOldEdge base)).insertIdx
        (sites.secondPort.val + 1) (pairChordSecondEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simp only [List.length_map, index, PairChordCyclicInsert.pos]
    split_ifs <;> omega
  have hvalue := get_of_eq hrow index htarget (by
    simpa only [List.get_eq_getElem] using hinsertion)
  have hold := inserted_old_value_map (base.left.get sites.secondRow).ports
    (pairChordOldEdge base) (pairChordSecondEdge base) sites.secondPort port
  change sites.secondTargetPorts[index] = _
  calc
    sites.secondTargetPorts[index] =
        (((base.left.get sites.secondRow).ports.map (pairChordOldEdge base)).insertIdx
          (sites.secondPort.val + 1) (pairChordSecondEdge base))[index] := by
      simpa only [List.get_eq_getElem] using hvalue
    _ = pairChordOldEdge base ((base.left.get sites.secondRow).ports.get port) := by
      simpa [index, List.get_eq_getElem] using hold

/-- Old ports of the second selected row keep their successors. -/
theorem PairChordSelectedRows.secondOldMapPort_next
    {base : RawCode} (sites : PairChordSelectedRows base)
    (port : Fin (base.left.get sites.secondRow).ports.length)
    (hneq : port ≠ sites.secondPort) :
    (sites.rawCode.left.get sites.secondTargetRow).nextPort
      (sites.secondOldMapPort port) =
    pairChordOldEdge base ((base.left.get sites.secondRow).nextPort port) := by
  let index := (PairChordCyclicInsert.pos sites.secondPort.val port.val + 1) %
    sites.secondTargetPorts.length
  have hrow := sites.secondRow_ports
  change sites.secondTargetPorts = _ at hrow
  have htarget : index < sites.secondTargetPorts.length := by
    exact Nat.mod_lt _ (by rw [sites.secondTargetPorts_length]; omega)
  have hinsertion : index <
      (((base.left.get sites.secondRow).ports.map (pairChordOldEdge base)).insertIdx
        (sites.secondPort.val + 1) (pairChordSecondEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simpa only [List.length_map, ← sites.secondTargetPorts_length] using htarget
  have hvalue := get_of_eq hrow index htarget (by
    simpa only [List.get_eq_getElem] using hinsertion)
  have hold := inserted_old_next_map (base.left.get sites.secondRow).ports
    (pairChordOldEdge base) (pairChordSecondEdge base) sites.secondPort port hneq
  change sites.secondTargetPorts[index] = _
  calc
    sites.secondTargetPorts[index] =
        (((base.left.get sites.secondRow).ports.map (pairChordOldEdge base)).insertIdx
          (sites.secondPort.val + 1) (pairChordSecondEdge base))[index] := by
      simpa only [List.get_eq_getElem] using hvalue
    _ = pairChordOldEdge base ((base.left.get sites.secondRow).nextPort port) := by
      simpa [index, sites.secondTargetPorts_length,
        Row.nextPort, List.get_eq_getElem] using hold


/-- For matched rotations, at every port of the second selected row other than its anchor, the
    marker map rotation table of the pair-chord code agrees with that of the base code. -/
theorem PairChordSelectedRows.secondOldRotation_nonanchor
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (port : Fin (base.left.get sites.secondRow).ports.length)
    (hneq : port ≠ sites.secondPort) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.left.get sites.secondRow).ports.get port).val]? =
    (markerMapNumericTables (toMapCode base baseRotation)).1[
      2 * ((base.left.get sites.secondRow).ports.get port).val]? := by
  have htarget := markerMapNumericTables_toMapCode_left_port
    sites.rawCode targetRotation htargetRotation
    sites.secondTargetRow (sites.secondOldMapPort port)
  rw [sites.secondOldMapPort_current,
    sites.secondOldMapPort_next port hneq] at htarget
  have hbase := markerMapNumericTables_toMapCode_left_port
    base baseRotation hbaseRotation sites.secondRow port
  simpa [pairChordOldEdge] using htarget.trans hbase.symm

end SymPlGH.Bridge
