module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordNewLeft

/-!
# Fresh right-dart successors for a pair chord

The appended binary right row has two ports in their physical order.
Its canonical rotation exchanges the two fresh right darts.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- The appended binary right row. -/
def PairChordSelectedRows.pairTargetRightRow {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin sites.rawCode.right.length :=
  ⟨base.right.length, by simp [PairChordSelectedRows.rawCode]⟩

/-- The new right row carries the two chord edges. -/
theorem PairChordSelectedRows.pairTargetRightRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.right.get sites.pairTargetRightRow).ports =
      [pairChordFirstEdge base, pairChordSecondEdge base] := by
  simp [PairChordSelectedRows.pairTargetRightRow,
    PairChordSelectedRows.rawCode]

/-- The first new port of the pair target's right row. -/
def PairChordSelectedRows.pairRightFirstPort {base : RawCode}
    (sites : PairChordSelectedRows base) :
    Fin (sites.rawCode.right.get sites.pairTargetRightRow).ports.length :=
  Fin.cast (congrArg List.length sites.pairTargetRightRow_ports).symm
    (0 : Fin 2)

/-- The second new port of the pair target's right row. -/
def PairChordSelectedRows.pairRightSecondPort {base : RawCode}
    (sites : PairChordSelectedRows base) :
    Fin (sites.rawCode.right.get sites.pairTargetRightRow).ports.length :=
  Fin.cast (congrArg List.length sites.pairTargetRightRow_ports).symm
    (1 : Fin 2)

/-- The first port of the new right row is the first chord edge. -/
theorem PairChordSelectedRows.pairRightFirst_current
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.right.get sites.pairTargetRightRow).ports.get
      sites.pairRightFirstPort = pairChordFirstEdge base := by
  have h : (sites.rawCode.right.get sites.pairTargetRightRow).ports[
      sites.pairRightFirstPort.val]? = some (pairChordFirstEdge base) := by
    change (sites.rawCode.right.get sites.pairTargetRightRow).ports[0]? = _
    rw [sites.pairTargetRightRow_ports]
    rfl
  rw [List.getElem?_eq_getElem sites.pairRightFirstPort.isLt] at h
  exact Option.some.inj h

/-- The port after the first port of the new right row is the second chord edge. -/
theorem PairChordSelectedRows.pairRightFirst_next
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.right.get sites.pairTargetRightRow).nextPort
      sites.pairRightFirstPort = pairChordSecondEdge base := by
  have hlen : (sites.rawCode.right.get sites.pairTargetRightRow).ports.length = 2 := by
    rw [sites.pairTargetRightRow_ports]
    rfl
  have hmod : (sites.pairRightFirstPort.val + 1) %
      (sites.rawCode.right.get sites.pairTargetRightRow).ports.length = 1 := by
    rw [show sites.pairRightFirstPort.val = 0 from rfl, hlen]
  have h : (sites.rawCode.right.get sites.pairTargetRightRow).ports[
      (sites.pairRightFirstPort.val + 1) %
        (sites.rawCode.right.get sites.pairTargetRightRow).ports.length]? =
        some (pairChordSecondEdge base) := by
    rw [hmod, sites.pairTargetRightRow_ports]
    rfl
  have hindex : (sites.pairRightFirstPort.val + 1) %
      (sites.rawCode.right.get sites.pairTargetRightRow).ports.length <
      (sites.rawCode.right.get sites.pairTargetRightRow).ports.length := by
    rw [hmod, hlen]
    decide
  rw [List.getElem?_eq_getElem hindex] at h
  exact Option.some.inj h

/-- The second port of the new right row is the second chord edge. -/
theorem PairChordSelectedRows.pairRightSecond_current
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.right.get sites.pairTargetRightRow).ports.get
      sites.pairRightSecondPort = pairChordSecondEdge base := by
  have h : (sites.rawCode.right.get sites.pairTargetRightRow).ports[
      sites.pairRightSecondPort.val]? = some (pairChordSecondEdge base) := by
    change (sites.rawCode.right.get sites.pairTargetRightRow).ports[1]? = _
    rw [sites.pairTargetRightRow_ports]
    rfl
  rw [List.getElem?_eq_getElem sites.pairRightSecondPort.isLt] at h
  exact Option.some.inj h

/-- The port after the second port of the new right row is the first chord edge. -/
theorem PairChordSelectedRows.pairRightSecond_next
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.right.get sites.pairTargetRightRow).nextPort
      sites.pairRightSecondPort = pairChordFirstEdge base := by
  have hlen : (sites.rawCode.right.get sites.pairTargetRightRow).ports.length = 2 := by
    rw [sites.pairTargetRightRow_ports]
    rfl
  have hmod : (sites.pairRightSecondPort.val + 1) %
      (sites.rawCode.right.get sites.pairTargetRightRow).ports.length = 0 := by
    rw [show sites.pairRightSecondPort.val = 1 from rfl, hlen]
  have h : (sites.rawCode.right.get sites.pairTargetRightRow).ports[
      (sites.pairRightSecondPort.val + 1) %
        (sites.rawCode.right.get sites.pairTargetRightRow).ports.length]? =
        some (pairChordFirstEdge base) := by
    rw [hmod, sites.pairTargetRightRow_ports]
    rfl
  have hindex : (sites.pairRightSecondPort.val + 1) %
      (sites.rawCode.right.get sites.pairTargetRightRow).ports.length <
      (sites.rawCode.right.get sites.pairTargetRightRow).ports.length := by
    rw [hmod, hlen]
    decide
  rw [List.getElem?_eq_getElem hindex] at h
  exact Option.some.inj h

/-- For a rotation matching the code, the marker map tables send the right dart of each port of a
    right row to the right dart of the next port of that row. -/
theorem markerMapNumericTables_toMapCode_right_port
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (row : Fin code.right.length)
    (port : Fin (code.right.get row).ports.length) :
    (markerMapNumericTables (toMapCode code rotation)).1[
      2 * ((code.right.get row).ports.get port).val + 1]? =
      some (2 * ((code.right.get row).nextPort port).val + 1) := by
  let edge := (code.right.get row).ports.get port
  have hindex : 2 * edge.val + 1 < code.edgeCount * 2 := by
    have h := edge.isLt
    omega
  have hdart : (⟨2 * edge.val + 1, hindex⟩ :
      Fin (code.edgeCount * 2)) = dartEquiv code (edge, true) := by
    apply Fin.ext
    simp [dartEquiv_rank, dartRank]
  have hrotate := hrotation.2
    (code.right.get row) (List.get_mem code.right row) port
  change (markerMapNumericTables (toMapCode code rotation)).1[
    2 * edge.val + 1]? = _
  rw [show (markerMapNumericTables (toMapCode code rotation)).1[
      2 * edge.val + 1]? =
        some ((toMapCode code rotation).rotation
          ⟨2 * edge.val + 1, hindex⟩).val from by
    simp [markerMapNumericTables, hindex]]
  change some ((transportPerm (dartEquiv code) rotation)
    ⟨2 * edge.val + 1, hindex⟩).val = _
  rw [hdart]
  change some (dartEquiv code
    (rotation ((dartEquiv code).symm
      (dartEquiv code (edge, true))))).val = _
  rw [Equiv.symm_apply_apply]
  change rotation (edge, true) =
    ((code.right.get row).nextPort port, true) at hrotate
  rw [hrotate]
  simp [dartEquiv_rank, dartRank]


/-- In the map of the pair chord code, the right dart of the first chord edge rotates to the right
    dart of the second chord edge. -/
theorem PairChordSelectedRows.pair_right_first_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart sites.rawCode))
    (hrotation : RotationMatches sites.rawCode rotation) :
    (markerMapNumericTables (toMapCode sites.rawCode rotation)).1[
      2 * (pairChordFirstEdge base).val + 1]? =
      some (2 * (pairChordSecondEdge base).val + 1) := by
  simpa only [sites.pairRightFirst_current, sites.pairRightFirst_next] using
    markerMapNumericTables_toMapCode_right_port sites.rawCode rotation hrotation
      sites.pairTargetRightRow sites.pairRightFirstPort

/-- In the map of the pair chord code, the right dart of the second chord edge rotates to the right
    dart of the first chord edge. -/
theorem PairChordSelectedRows.pair_right_second_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart sites.rawCode))
    (hrotation : RotationMatches sites.rawCode rotation) :
    (markerMapNumericTables (toMapCode sites.rawCode rotation)).1[
      2 * (pairChordSecondEdge base).val + 1]? =
      some (2 * (pairChordFirstEdge base).val + 1) := by
  simpa only [sites.pairRightSecond_current, sites.pairRightSecond_next] using
    markerMapNumericTables_toMapCode_right_port sites.rawCode rotation hrotation
      sites.pairTargetRightRow sites.pairRightSecondPort


end SymPlGH.Bridge
