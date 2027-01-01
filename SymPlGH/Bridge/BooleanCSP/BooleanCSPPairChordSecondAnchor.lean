module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRowReadout
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordUnitIncidence
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort

/-!
# Second selected corner of a pair chord

The second modified variable row keeps its named old edge at the
selected position and puts the fresh edge immediately after it.
The final theorem reads this successor in the canonical numeric map.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- The second modified variable row as a list with the enlarged edge type. -/
def PairChordSelectedRows.secondTargetPorts {base : RawCode}
    (sites : PairChordSelectedRows base) : List (Fin (base.edgeCount + 2)) :=
  (sites.extendedLeftRows[sites.secondRow.val]'(by
    simp [PairChordSelectedRows.extendedLeftRows,
      pairChordLiftedLeftRows])).ports

/-- The second selected row has one more target port than it has ports. -/
theorem PairChordSelectedRows.secondTargetPorts_length
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.secondTargetPorts.length =
      (base.left.get sites.secondRow).ports.length + 1 := by
  have h := congrArg List.length sites.secondRow_ports
  change sites.secondTargetPorts.length = _ at h
  change sites.secondTargetPorts.length = _
  have hle : sites.secondPort.val + 1 ≤
      ((base.left[sites.secondRow.val]).ports.map (pairChordOldEdge base)).length := by
    simp
  calc
    sites.secondTargetPorts.length =
        (((base.left[sites.secondRow.val]).ports.map
          (pairChordOldEdge base)).insertIdx
            (sites.secondPort.val + 1) (pairChordSecondEdge base)).length :=
      h
    _ = (base.left.get sites.secondRow).ports.length + 1 := by
      rw [List.length_insertIdx_of_le_length hle]
      simp [List.get_eq_getElem]

/-- The old selected position in the second modified variable row. -/
def PairChordSelectedRows.secondAnchorPort {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin sites.secondTargetPorts.length :=
  ⟨sites.secondPort.val, by
    rw [sites.secondTargetPorts_length]
    omega⟩

/-- The second anchor port of the second target row is the old second edge. -/
theorem PairChordSelectedRows.secondAnchor_current_optional
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.secondTargetPorts[sites.secondPort.val]? =
      some (pairChordOldEdge base sites.secondEdge) := by
  have h := sites.secondRow_ports
  change sites.secondTargetPorts = _ at h
  have hlookup := congrArg (fun l : List (Fin (base.edgeCount + 2)) =>
    l[sites.secondPort.val]?) h
  rw [hlookup]
  have hlen : sites.secondPort.val <
      ((base.left[sites.secondRow.val]).ports.map (pairChordOldEdge base)).length := by
    simpa only [List.length_map, List.get_eq_getElem] using sites.secondPort.isLt
  have hnew : sites.secondPort.val <
      (((base.left[sites.secondRow.val]).ports.map (pairChordOldEdge base)).insertIdx
        (sites.secondPort.val + 1) (pairChordSecondEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by omega)]
    omega
  rw [List.getElem?_eq_getElem hnew]
  rw [List.getElem_insertIdx_of_lt (by omega) hnew]
  simp [PairChordSelectedRows.secondEdge]

/-- The second target ports have the second pair-chord edge right after the second selected port. -/
theorem PairChordSelectedRows.secondAnchor_next_optional
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.secondTargetPorts[sites.secondPort.val + 1]? =
      some (pairChordSecondEdge base) := by
  have h := sites.secondRow_ports
  change sites.secondTargetPorts = _ at h
  have hlookup := congrArg (fun l : List (Fin (base.edgeCount + 2)) =>
    l[sites.secondPort.val + 1]?) h
  rw [hlookup]
  have hnew : sites.secondPort.val + 1 <
      (((base.left[sites.secondRow.val]).ports.map (pairChordOldEdge base)).insertIdx
        (sites.secondPort.val + 1) (pairChordSecondEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simp
  rw [List.getElem?_eq_getElem hnew]
  rw [List.getElem_insertIdx_self hnew]

/-- The second row index transported to the enlarged incidence code. -/
def PairChordSelectedRows.secondTargetRow {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin sites.rawCode.left.length :=
  ⟨sites.secondRow.val, by simpa only [sites.rawCode_left_length] using sites.secondRow.isLt⟩

/-- The second target row of the raw code has the second target ports as its ports. -/
theorem PairChordSelectedRows.secondTargetRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.secondTargetRow).ports =
      sites.secondTargetPorts := by
  rfl

/-- The second selected position in the row type used by the map. -/
def PairChordSelectedRows.secondMapPort {base : RawCode}
    (sites : PairChordSelectedRows base) :
    Fin (sites.rawCode.left.get sites.secondTargetRow).ports.length :=
  Fin.cast (congrArg List.length sites.secondTargetRow_ports).symm
    sites.secondAnchorPort

/-- The second map port of the second target row is the old second edge. -/
theorem PairChordSelectedRows.secondMapPort_current
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.secondTargetRow).ports.get
      sites.secondMapPort = pairChordOldEdge base sites.secondEdge := by
  have hportVal : sites.secondMapPort.val = sites.secondPort.val := rfl
  have h : (sites.rawCode.left.get sites.secondTargetRow).ports[sites.secondMapPort.val]? =
      some (pairChordOldEdge base sites.secondEdge) := by
    change sites.secondTargetPorts[sites.secondMapPort.val]? = _
    rw [hportVal]
    exact sites.secondAnchor_current_optional
  rw [List.getElem?_eq_getElem sites.secondMapPort.isLt] at h
  exact Option.some.inj h

/-- The port after the second map port is the second chord edge. -/
theorem PairChordSelectedRows.secondMapPort_next
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.secondTargetRow).nextPort
      sites.secondMapPort = pairChordSecondEdge base := by
  have hportVal : sites.secondMapPort.val = sites.secondPort.val := rfl
  have hbound : sites.secondPort.val + 1 < sites.secondTargetPorts.length := by
    rw [sites.secondTargetPorts_length]
    omega
  have hmod : (sites.secondMapPort.val + 1) %
      (sites.rawCode.left.get sites.secondTargetRow).ports.length =
      sites.secondPort.val + 1 := Nat.mod_eq_of_lt hbound
  have h : (sites.rawCode.left.get sites.secondTargetRow).ports[
      (sites.secondMapPort.val + 1) %
        (sites.rawCode.left.get sites.secondTargetRow).ports.length]? =
      some (pairChordSecondEdge base) := by
    rw [hmod]
    change sites.secondTargetPorts[sites.secondPort.val + 1]? = _
    exact sites.secondAnchor_next_optional
  have hindex : (sites.secondMapPort.val + 1) %
      (sites.rawCode.left.get sites.secondTargetRow).ports.length <
      (sites.rawCode.left.get sites.secondTargetRow).ports.length := by
    rw [hmod, sites.secondTargetRow_ports]
    exact hbound
  rw [List.getElem?_eq_getElem hindex] at h
  exact Option.some.inj h

/-- The canonical numeric map sends the selected old left dart to
the second fresh left dart. -/
theorem PairChordSelectedRows.second_map_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart sites.rawCode))
    (hrotation : RotationMatches sites.rawCode rotation) :
    (markerMapNumericTables (toMapCode sites.rawCode rotation)).1[
      2 * (pairChordOldEdge base sites.secondEdge).val]? =
      some (2 * (pairChordSecondEdge base).val) := by
  simpa only [sites.secondMapPort_current, sites.secondMapPort_next] using
    markerMapNumericTables_toMapCode_left_port sites.rawCode rotation hrotation
      sites.secondTargetRow sites.secondMapPort

end SymPlGH.Bridge
