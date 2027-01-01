module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordFirstAnchor
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordSecondAnchor

/-!
# Fresh left-dart successors for a pair chord

Each inserted edge takes its selected old corner's former successor.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

private theorem inserted_new_next_map {e n : ℕ}
    (old : List (Fin e)) (lift : Fin e → Fin n)
    (new : Fin n) (i : Fin old.length) :
    ((old.map lift).insertIdx (i.val + 1) new)[
      (i.val + 2) % (old.length + 1)]'(by
        rw [List.length_insertIdx_of_le_length (by simp)]
        simp only [List.length_map]
        exact Nat.mod_lt _ (by omega)) =
    lift (old[(i.val + 1) % old.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) := by
  have h := PairChordCyclicInsert.next_new
    (old.map lift) new i.val (by simp [i.isLt])
  simpa only [List.length_map, List.getElem_map] using h

/-- First fresh edge as a port of the enlarged first row. -/
def PairChordSelectedRows.firstNewMapPort {base : RawCode}
    (sites : PairChordSelectedRows base) :
    Fin (sites.rawCode.left.get sites.firstTargetRow).ports.length :=
  ⟨sites.firstPort.val + 1, by
    change sites.firstPort.val + 1 < sites.firstTargetPorts.length
    rw [sites.firstTargetPorts_length]
    omega⟩

/-- The new map port of the first target row carries the first chord edge. -/
theorem PairChordSelectedRows.firstNewMapPort_current
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.firstTargetRow).ports.get
      sites.firstNewMapPort = pairChordFirstEdge base := by
  have h : (sites.rawCode.left.get sites.firstTargetRow).ports[
      sites.firstNewMapPort.val]? = some (pairChordFirstEdge base) := by
    change sites.firstTargetPorts[sites.firstPort.val + 1]? = _
    exact sites.firstAnchor_next_optional
  rw [List.getElem?_eq_getElem sites.firstNewMapPort.isLt] at h
  exact Option.some.inj h

/-- The port after the new map port of the first target row is the next old edge. -/
theorem PairChordSelectedRows.firstNewMapPort_next
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.firstTargetRow).nextPort
      sites.firstNewMapPort =
    pairChordOldEdge base ((base.left.get sites.firstRow).nextPort sites.firstPort) := by
  have hrow := sites.firstRow_ports
  change sites.firstTargetPorts = _ at hrow
  have hnext := inserted_new_next_map
    (base.left.get sites.firstRow).ports
    (pairChordOldEdge base) (pairChordFirstEdge base) sites.firstPort
  have hlen : sites.firstTargetPorts.length =
      (base.left.get sites.firstRow).ports.length + 1 :=
    sites.firstTargetPorts_length
  let index := (sites.firstPort.val + 2) % sites.firstTargetPorts.length
  have htarget : index < sites.firstTargetPorts.length := by
    exact Nat.mod_lt _ (by rw [hlen]; omega)
  have hinsertion : index <
      (((base.left.get sites.firstRow).ports.map (pairChordOldEdge base)).insertIdx
        (sites.firstPort.val + 1) (pairChordFirstEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simpa only [List.length_map, ← hlen] using htarget
  have hlookup := congrArg (fun l : List (Fin (base.edgeCount + 2)) =>
    l[index]?) hrow
  rw [List.getElem?_eq_getElem htarget] at hlookup
  have hinsertion' : index <
      (((base.left[sites.firstRow.val]).ports.map (pairChordOldEdge base)).insertIdx
        (sites.firstPort.val + 1) (pairChordFirstEdge base)).length := by
    simpa only [List.get_eq_getElem] using hinsertion
  rw [List.getElem?_eq_getElem hinsertion'] at hlookup
  have hvalue : sites.firstTargetPorts[index] =
      pairChordOldEdge base ((base.left.get sites.firstRow).nextPort sites.firstPort) := by
    calc
      sites.firstTargetPorts[index] =
          (((base.left.get sites.firstRow).ports.map (pairChordOldEdge base)).insertIdx
            (sites.firstPort.val + 1) (pairChordFirstEdge base))[index] := by
        simpa only [List.get_eq_getElem] using Option.some.inj hlookup
      _ = pairChordOldEdge base
          ((base.left.get sites.firstRow).nextPort sites.firstPort) := by
        simpa only [index, hlen, Row.nextPort, List.get_eq_getElem,
          List.length_map] using hnext
  change sites.firstTargetPorts[index] = _
  exact hvalue


/-- For a rotation matching the raw code, the first marker-map table sends position `2 * (first
    pair-chord edge)` to twice the old edge of the port after the first selected port. -/
theorem PairChordSelectedRows.first_new_map_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart sites.rawCode))
    (hrotation : RotationMatches sites.rawCode rotation) :
    (markerMapNumericTables (toMapCode sites.rawCode rotation)).1[
      2 * (pairChordFirstEdge base).val]? =
      some (2 * (pairChordOldEdge base
        ((base.left.get sites.firstRow).nextPort sites.firstPort)).val) := by
  simpa only [sites.firstNewMapPort_current, sites.firstNewMapPort_next] using
    markerMapNumericTables_toMapCode_left_port sites.rawCode rotation hrotation
      sites.firstTargetRow sites.firstNewMapPort

/-- Second fresh edge as a port of the enlarged second row. -/
def PairChordSelectedRows.secondNewMapPort {base : RawCode}
    (sites : PairChordSelectedRows base) :
    Fin (sites.rawCode.left.get sites.secondTargetRow).ports.length :=
  ⟨sites.secondPort.val + 1, by
    change sites.secondPort.val + 1 < sites.secondTargetPorts.length
    rw [sites.secondTargetPorts_length]
    omega⟩

/-- The new map port of the second target row carries the second chord edge. -/
theorem PairChordSelectedRows.secondNewMapPort_current
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.secondTargetRow).ports.get
      sites.secondNewMapPort = pairChordSecondEdge base := by
  have h : (sites.rawCode.left.get sites.secondTargetRow).ports[
      sites.secondNewMapPort.val]? = some (pairChordSecondEdge base) := by
    change sites.secondTargetPorts[sites.secondPort.val + 1]? = _
    exact sites.secondAnchor_next_optional
  rw [List.getElem?_eq_getElem sites.secondNewMapPort.isLt] at h
  exact Option.some.inj h

/-- The port after the new map port of the second target row is the next old edge. -/
theorem PairChordSelectedRows.secondNewMapPort_next
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.secondTargetRow).nextPort
      sites.secondNewMapPort =
    pairChordOldEdge base ((base.left.get sites.secondRow).nextPort sites.secondPort) := by
  have hrow := sites.secondRow_ports
  change sites.secondTargetPorts = _ at hrow
  have hnext := inserted_new_next_map
    (base.left.get sites.secondRow).ports
    (pairChordOldEdge base) (pairChordSecondEdge base) sites.secondPort
  have hlen : sites.secondTargetPorts.length =
      (base.left.get sites.secondRow).ports.length + 1 :=
    sites.secondTargetPorts_length
  let index := (sites.secondPort.val + 2) % sites.secondTargetPorts.length
  have htarget : index < sites.secondTargetPorts.length := by
    exact Nat.mod_lt _ (by rw [hlen]; omega)
  have hinsertion : index <
      (((base.left.get sites.secondRow).ports.map (pairChordOldEdge base)).insertIdx
        (sites.secondPort.val + 1) (pairChordSecondEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simpa only [List.length_map, ← hlen] using htarget
  have hlookup := congrArg (fun l : List (Fin (base.edgeCount + 2)) =>
    l[index]?) hrow
  rw [List.getElem?_eq_getElem htarget] at hlookup
  have hinsertion' : index <
      (((base.left[sites.secondRow.val]).ports.map (pairChordOldEdge base)).insertIdx
        (sites.secondPort.val + 1) (pairChordSecondEdge base)).length := by
    simpa only [List.get_eq_getElem] using hinsertion
  rw [List.getElem?_eq_getElem hinsertion'] at hlookup
  have hvalue : sites.secondTargetPorts[index] =
      pairChordOldEdge base ((base.left.get sites.secondRow).nextPort sites.secondPort) := by
    calc
      sites.secondTargetPorts[index] =
          (((base.left.get sites.secondRow).ports.map (pairChordOldEdge base)).insertIdx
            (sites.secondPort.val + 1) (pairChordSecondEdge base))[index] := by
        simpa only [List.get_eq_getElem] using Option.some.inj hlookup
      _ = pairChordOldEdge base
          ((base.left.get sites.secondRow).nextPort sites.secondPort) := by
        simpa only [index, hlen, Row.nextPort, List.get_eq_getElem,
          List.length_map] using hnext
  change sites.secondTargetPorts[index] = _
  exact hvalue


/-- For a rotation matching the raw code, the first marker-map table sends position `2 * (second
    pair-chord edge)` to twice the old edge of the port after the second selected port. -/
theorem PairChordSelectedRows.second_new_map_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart sites.rawCode))
    (hrotation : RotationMatches sites.rawCode rotation) :
    (markerMapNumericTables (toMapCode sites.rawCode rotation)).1[
      2 * (pairChordSecondEdge base).val]? =
      some (2 * (pairChordOldEdge base
        ((base.left.get sites.secondRow).nextPort sites.secondPort)).val) := by
  simpa only [sites.secondNewMapPort_current, sites.secondNewMapPort_next] using
    markerMapNumericTables_toMapCode_left_port sites.rawCode rotation hrotation
      sites.secondTargetRow sites.secondNewMapPort

end SymPlGH.Bridge
