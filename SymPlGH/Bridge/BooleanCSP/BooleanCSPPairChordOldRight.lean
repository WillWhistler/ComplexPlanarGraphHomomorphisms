module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordNewRight

/-!
# Old right rows under one pair-chord insertion

Every old constraint row is lifted without a change of cyclic order.
Its physical odd-dart rotation entries therefore match the base map.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- An old right-row index in the enlarged incidence code. -/
def PairChordSelectedRows.oldRightTargetRow {base : RawCode}
    (sites : PairChordSelectedRows base) (row : Fin base.right.length) :
    Fin sites.rawCode.right.length :=
  ⟨row.val, by simp [PairChordSelectedRows.rawCode]⟩

/-- An old right row keeps its ports, renamed to the old edges. -/
theorem PairChordSelectedRows.oldRightTargetRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.right.length) :
    (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports =
      (base.right.get row).ports.map (pairChordOldEdge base) := by
  simp [PairChordSelectedRows.oldRightTargetRow,
    PairChordSelectedRows.rawCode, List.getElem_append_left]

/-- An old right-row port in the enlarged incidence code. -/
def PairChordSelectedRows.oldRightTargetPort {base : RawCode}
    (sites : PairChordSelectedRows base)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length) :
    Fin (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports.length :=
  Fin.cast (by
    rw [sites.oldRightTargetRow_ports]
    simp) port

/-- The port of an old right row, moved to its target row and port in the pair-chord code, carries
    the old edge's image `pairChordOldEdge`. -/
theorem PairChordSelectedRows.oldRightTargetPort_current
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length) :
    (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports.get
      (sites.oldRightTargetPort row port) =
        pairChordOldEdge base ((base.right.get row).ports.get port) := by
  have h : (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports[
      (sites.oldRightTargetPort row port).val]? =
      some (pairChordOldEdge base ((base.right.get row).ports.get port)) := by
    change (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports[port.val]? = _
    rw [sites.oldRightTargetRow_ports]
    change ((base.right.get row).ports.map (pairChordOldEdge base))[port.val]? =
      some (pairChordOldEdge base ((base.right.get row).ports[port.val]))
    rw [List.getElem?_map, List.getElem?_eq_getElem port.isLt]
    rfl
  rw [List.getElem?_eq_getElem (sites.oldRightTargetPort row port).isLt] at h
  exact Option.some.inj h

/-- The rotation of an old right row is unchanged. -/
theorem PairChordSelectedRows.oldRightTargetPort_next
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length) :
    (sites.rawCode.right.get (sites.oldRightTargetRow row)).nextPort
      (sites.oldRightTargetPort row port) =
        pairChordOldEdge base ((base.right.get row).nextPort port) := by
  have hmod : ((sites.oldRightTargetPort row port).val + 1) %
      (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports.length =
      (port.val + 1) % (base.right.get row).ports.length := by
    rw [show (sites.oldRightTargetPort row port).val = port.val from rfl,
      sites.oldRightTargetRow_ports]
    simp
  have h : (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports[
      ((sites.oldRightTargetPort row port).val + 1) %
        (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports.length]? =
        some (pairChordOldEdge base ((base.right.get row).nextPort port)) := by
    rw [hmod, sites.oldRightTargetRow_ports]
    change ((base.right.get row).ports.map (pairChordOldEdge base))[
      (port.val + 1) % (base.right.get row).ports.length]? = _
    rw [List.getElem?_map, List.getElem?_eq_getElem
      (Nat.mod_lt _ (by have := port.isLt; omega))]
    rfl
  have hindex : ((sites.oldRightTargetPort row port).val + 1) %
      (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports.length <
      (sites.rawCode.right.get (sites.oldRightTargetRow row)).ports.length :=
    Nat.mod_lt _ (by
      have := (sites.oldRightTargetPort row port).isLt
      omega)
  rw [List.getElem?_eq_getElem hindex] at h
  exact Option.some.inj h

/-- For matched rotations, the marker map rotation table of the pair-chord code agrees with that of
    the base code at the odd entry of each port of an old right row. -/
theorem PairChordSelectedRows.oldRightRotation_atPort
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.right.get row).ports.get port).val + 1]? =
    (markerMapNumericTables (toMapCode base baseRotation)).1[
      2 * ((base.right.get row).ports.get port).val + 1]? := by
  have htarget := markerMapNumericTables_toMapCode_right_port
    sites.rawCode targetRotation htargetRotation
    (sites.oldRightTargetRow row) (sites.oldRightTargetPort row port)
  rw [sites.oldRightTargetPort_current,
    sites.oldRightTargetPort_next] at htarget
  have hbase := markerMapNumericTables_toMapCode_right_port
    base baseRotation hbaseRotation row port
  simpa [pairChordOldEdge] using htarget.trans hbase.symm

end SymPlGH.Bridge
