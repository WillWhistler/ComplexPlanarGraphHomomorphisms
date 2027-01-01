module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRowReadout
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordUnitIncidence
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort

/-!
# First selected corner of a pair chord

The first modified variable row keeps its named old edge at the
selected position and puts the fresh edge immediately after it.
The final theorem reads this successor in the canonical numeric map.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- The first modified variable row as a list with the enlarged edge type. -/
def PairChordSelectedRows.firstTargetPorts {base : RawCode}
    (sites : PairChordSelectedRows base) : List (Fin (base.edgeCount + 2)) :=
  (sites.extendedLeftRows[sites.firstRow.val]'(by
    simp [PairChordSelectedRows.extendedLeftRows,
      pairChordLiftedLeftRows])).ports

/-- The first selected row has one more target port than it has ports. -/
theorem PairChordSelectedRows.firstTargetPorts_length
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.firstTargetPorts.length =
      (base.left.get sites.firstRow).ports.length + 1 := by
  have h := congrArg List.length sites.firstRow_ports
  change sites.firstTargetPorts.length = _ at h
  change sites.firstTargetPorts.length = _
  have hle : sites.firstPort.val + 1 ≤
      ((base.left[sites.firstRow.val]).ports.map (pairChordOldEdge base)).length := by
    simp
  calc
    sites.firstTargetPorts.length =
        (((base.left[sites.firstRow.val]).ports.map
          (pairChordOldEdge base)).insertIdx
            (sites.firstPort.val + 1) (pairChordFirstEdge base)).length :=
      h
    _ = (base.left.get sites.firstRow).ports.length + 1 := by
      rw [List.length_insertIdx_of_le_length hle]
      simp [List.get_eq_getElem]

/-- The old selected position in the first modified variable row. -/
def PairChordSelectedRows.firstAnchorPort {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin sites.firstTargetPorts.length :=
  ⟨sites.firstPort.val, by
    rw [sites.firstTargetPorts_length]
    omega⟩

/-- The first anchor port of the first target row is the old first edge. -/
theorem PairChordSelectedRows.firstAnchor_current_optional
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.firstTargetPorts[sites.firstPort.val]? =
      some (pairChordOldEdge base sites.firstEdge) := by
  have h := sites.firstRow_ports
  change sites.firstTargetPorts = _ at h
  have hlookup := congrArg (fun l : List (Fin (base.edgeCount + 2)) =>
    l[sites.firstPort.val]?) h
  rw [hlookup]
  have hlen : sites.firstPort.val <
      ((base.left[sites.firstRow.val]).ports.map (pairChordOldEdge base)).length := by
    simpa only [List.length_map, List.get_eq_getElem] using sites.firstPort.isLt
  have hnew : sites.firstPort.val <
      (((base.left[sites.firstRow.val]).ports.map (pairChordOldEdge base)).insertIdx
        (sites.firstPort.val + 1) (pairChordFirstEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by omega)]
    omega
  rw [List.getElem?_eq_getElem hnew]
  rw [List.getElem_insertIdx_of_lt (by omega) hnew]
  simp [PairChordSelectedRows.firstEdge]

/-- The entry of the first target ports just after the first anchor port is the first chord edge. -/
theorem PairChordSelectedRows.firstAnchor_next_optional
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.firstTargetPorts[sites.firstPort.val + 1]? =
      some (pairChordFirstEdge base) := by
  have h := sites.firstRow_ports
  change sites.firstTargetPorts = _ at h
  have hlookup := congrArg (fun l : List (Fin (base.edgeCount + 2)) =>
    l[sites.firstPort.val + 1]?) h
  rw [hlookup]
  have hnew : sites.firstPort.val + 1 <
      (((base.left[sites.firstRow.val]).ports.map (pairChordOldEdge base)).insertIdx
        (sites.firstPort.val + 1) (pairChordFirstEdge base)).length := by
    rw [List.length_insertIdx_of_le_length (by simp)]
    simp
  rw [List.getElem?_eq_getElem hnew]
  rw [List.getElem_insertIdx_self hnew]

/-- The first row index transported to the enlarged incidence code. -/
def PairChordSelectedRows.firstTargetRow {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin sites.rawCode.left.length :=
  ⟨sites.firstRow.val, by simpa only [sites.rawCode_left_length] using sites.firstRow.isLt⟩

/-- The ports of the first target row of the new code are the first target ports. -/
theorem PairChordSelectedRows.firstTargetRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.firstTargetRow).ports =
      sites.firstTargetPorts := by
  rfl

/-- The first selected position in the row type used by the map. -/
def PairChordSelectedRows.firstMapPort {base : RawCode}
    (sites : PairChordSelectedRows base) :
    Fin (sites.rawCode.left.get sites.firstTargetRow).ports.length :=
  Fin.cast (congrArg List.length sites.firstTargetRow_ports).symm
    sites.firstAnchorPort

/-- The first map port of the first target row is the old first edge. -/
theorem PairChordSelectedRows.firstMapPort_current
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.firstTargetRow).ports.get
      sites.firstMapPort = pairChordOldEdge base sites.firstEdge := by
  have hportVal : sites.firstMapPort.val = sites.firstPort.val := rfl
  have h : (sites.rawCode.left.get sites.firstTargetRow).ports[sites.firstMapPort.val]? =
      some (pairChordOldEdge base sites.firstEdge) := by
    change sites.firstTargetPorts[sites.firstMapPort.val]? = _
    rw [hportVal]
    exact sites.firstAnchor_current_optional
  rw [List.getElem?_eq_getElem sites.firstMapPort.isLt] at h
  exact Option.some.inj h

/-- The port after the first map port is the first chord edge. -/
theorem PairChordSelectedRows.firstMapPort_next
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left.get sites.firstTargetRow).nextPort
      sites.firstMapPort = pairChordFirstEdge base := by
  have hportVal : sites.firstMapPort.val = sites.firstPort.val := rfl
  have hbound : sites.firstPort.val + 1 < sites.firstTargetPorts.length := by
    rw [sites.firstTargetPorts_length]
    omega
  have hmod : (sites.firstMapPort.val + 1) %
      (sites.rawCode.left.get sites.firstTargetRow).ports.length =
      sites.firstPort.val + 1 := Nat.mod_eq_of_lt hbound
  have h : (sites.rawCode.left.get sites.firstTargetRow).ports[
      (sites.firstMapPort.val + 1) %
        (sites.rawCode.left.get sites.firstTargetRow).ports.length]? =
      some (pairChordFirstEdge base) := by
    rw [hmod]
    change sites.firstTargetPorts[sites.firstPort.val + 1]? = _
    exact sites.firstAnchor_next_optional
  have hindex : (sites.firstMapPort.val + 1) %
      (sites.rawCode.left.get sites.firstTargetRow).ports.length <
      (sites.rawCode.left.get sites.firstTargetRow).ports.length := by
    rw [hmod, sites.firstTargetRow_ports]
    exact hbound
  rw [List.getElem?_eq_getElem hindex] at h
  exact Option.some.inj h

/-- The canonical numeric map sends the selected old left dart to
the first fresh left dart. -/
theorem PairChordSelectedRows.first_map_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart sites.rawCode))
    (hrotation : RotationMatches sites.rawCode rotation) :
    (markerMapNumericTables (toMapCode sites.rawCode rotation)).1[
      2 * (pairChordOldEdge base sites.firstEdge).val]? =
      some (2 * (pairChordFirstEdge base).val) := by
  simpa only [sites.firstMapPort_current, sites.firstMapPort_next] using
    markerMapNumericTables_toMapCode_left_port sites.rawCode rotation hrotation
      sites.firstTargetRow sites.firstMapPort

end SymPlGH.Bridge
