module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordOldRight

/-!
# Unselected left rows under one pair-chord insertion

Every unselected variable row is lifted without changing cyclic order.
Its physical even-dart rotation entries therefore match the base map.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- An unselected left-row index in the enlarged incidence code. -/
def PairChordSelectedRows.otherLeftTargetRow {base : RawCode}
    (sites : PairChordSelectedRows base) (row : Fin base.left.length) :
    Fin sites.rawCode.left.length :=
  ⟨row.val, by simpa only [sites.rawCode_left_length] using row.isLt⟩

/-- An unselected left row keeps its ports, renamed to the old edges. -/
theorem PairChordSelectedRows.otherLeftTargetRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow) (hsecond : row ≠ sites.secondRow) :
    (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports =
      (base.left.get row).ports.map (pairChordOldEdge base) := by
  exact sites.otherRow_ports row hfirst hsecond

/-- An unselected left-row port in the enlarged incidence code. -/
def PairChordSelectedRows.otherLeftTargetPort {base : RawCode}
    (sites : PairChordSelectedRows base)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow) (hsecond : row ≠ sites.secondRow)
    (port : Fin (base.left.get row).ports.length) :
    Fin (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports.length :=
  Fin.cast (by
    rw [sites.otherLeftTargetRow_ports row hfirst hsecond]
    simp) port

/-- For a left row other than the two selected rows, the target port of each of its ports carries
    the old edge of that port. -/
theorem PairChordSelectedRows.otherLeftTargetPort_current
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow) (hsecond : row ≠ sites.secondRow)
    (port : Fin (base.left.get row).ports.length) :
    (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports.get
      (sites.otherLeftTargetPort row hfirst hsecond port) =
        pairChordOldEdge base ((base.left.get row).ports.get port) := by
  have h : (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports[
      (sites.otherLeftTargetPort row hfirst hsecond port).val]? =
      some (pairChordOldEdge base ((base.left.get row).ports.get port)) := by
    change (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports[port.val]? = _
    rw [sites.otherLeftTargetRow_ports row hfirst hsecond]
    change ((base.left.get row).ports.map (pairChordOldEdge base))[port.val]? =
      some (pairChordOldEdge base ((base.left.get row).ports[port.val]))
    rw [List.getElem?_map, List.getElem?_eq_getElem port.isLt]
    rfl
  rw [List.getElem?_eq_getElem (sites.otherLeftTargetPort row hfirst hsecond port).isLt] at h
  exact Option.some.inj h

/-- The rotation of an unselected left row is unchanged. -/
theorem PairChordSelectedRows.otherLeftTargetPort_next
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow) (hsecond : row ≠ sites.secondRow)
    (port : Fin (base.left.get row).ports.length) :
    (sites.rawCode.left.get (sites.otherLeftTargetRow row)).nextPort
      (sites.otherLeftTargetPort row hfirst hsecond port) =
        pairChordOldEdge base ((base.left.get row).nextPort port) := by
  have hmod : ((sites.otherLeftTargetPort row hfirst hsecond port).val + 1) %
      (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports.length =
      (port.val + 1) % (base.left.get row).ports.length := by
    rw [show (sites.otherLeftTargetPort row hfirst hsecond port).val = port.val from rfl,
      sites.otherLeftTargetRow_ports row hfirst hsecond]
    simp
  have h : (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports[
      ((sites.otherLeftTargetPort row hfirst hsecond port).val + 1) %
        (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports.length]? =
        some (pairChordOldEdge base ((base.left.get row).nextPort port)) := by
    rw [hmod, sites.otherLeftTargetRow_ports row hfirst hsecond]
    change ((base.left.get row).ports.map (pairChordOldEdge base))[
      (port.val + 1) % (base.left.get row).ports.length]? = _
    rw [List.getElem?_map, List.getElem?_eq_getElem
      (Nat.mod_lt _ (by have := port.isLt; omega))]
    rfl
  have hindex : ((sites.otherLeftTargetPort row hfirst hsecond port).val + 1) %
      (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports.length <
      (sites.rawCode.left.get (sites.otherLeftTargetRow row)).ports.length :=
    Nat.mod_lt _ (by
      have := (sites.otherLeftTargetPort row hfirst hsecond port).isLt
      omega)
  rw [List.getElem?_eq_getElem hindex] at h
  exact Option.some.inj h

/-- For a left row other than the two selected rows, the rotation table entry at each of its ports
    is the same in the new code as in the base code. -/
theorem PairChordSelectedRows.otherLeftRotation_atPort
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow) (hsecond : row ≠ sites.secondRow)
    (port : Fin (base.left.get row).ports.length) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.left.get row).ports.get port).val]? =
    (markerMapNumericTables (toMapCode base baseRotation)).1[
      2 * ((base.left.get row).ports.get port).val]? := by
  have htarget := markerMapNumericTables_toMapCode_left_port
    sites.rawCode targetRotation htargetRotation
    (sites.otherLeftTargetRow row) (sites.otherLeftTargetPort row hfirst hsecond port)
  rw [sites.otherLeftTargetPort_current row hfirst hsecond port,
    sites.otherLeftTargetPort_next row hfirst hsecond port] at htarget
  have hbase := markerMapNumericTables_toMapCode_left_port
    base baseRotation hbaseRotation row port
  simpa [pairChordOldEdge] using htarget.trans hbase.symm

end SymPlGH.Bridge
