module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordSelectedOldLeft
public import SymPlGH.Source.Map.MapPairChordJoinRotation

/-!
# Six changed rotation entries of a one-chord raw incidence map

The two selected old left darts and four fresh darts agree between
literal row insertion and the two-corner path join. Old entries and
pairing are compared separately.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Source

variable {base : RawCode} (sites : PairChordSelectedRows base)

/-- First selected old left dart in the source map. -/
def PairChordSelectedRows.firstCorner
    (rotation : Equiv.Perm (Dart base)) :
    Fin (toMapCode base rotation).dartCount :=
  ⟨2 * sites.firstEdge.val, by
    change 2 * sites.firstEdge.val < base.edgeCount * 2
    omega⟩

/-- Second selected old left dart in the source map. -/
def PairChordSelectedRows.secondCorner
    (rotation : Equiv.Perm (Dart base)) :
    Fin (toMapCode base rotation).dartCount :=
  ⟨2 * sites.secondEdge.val, by
    change 2 * sites.secondEdge.val < base.edgeCount * 2
    omega⟩

/-- The two chord edges are distinct. -/
theorem PairChordSelectedRows.firstEdge_ne_secondEdge
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    sites.firstEdge ≠ sites.secondEdge := by
  intro heq
  have hpos :
      (⟨sites.firstRow, sites.firstPort⟩ : RowPort base.left) =
      (⟨sites.secondRow, sites.secondPort⟩ : RowPort base.left) := by
    apply (edgeAt_bijective base.left hleft).1
    exact heq
  exact sites.differentRows (congrArg Sigma.fst hpos)

/-- The two chord corners are distinct. -/
theorem PairChordSelectedRows.firstCorner_ne_secondCorner
    (rotation : Equiv.Perm (Dart base))
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    sites.firstCorner rotation ≠ sites.secondCorner rotation := by
  intro h
  have hv := congrArg Fin.val h
  have hne := sites.firstEdge_ne_secondEdge hleft
  apply hne
  apply Fin.ext
  dsimp only [PairChordSelectedRows.firstCorner,
    PairChordSelectedRows.secondCorner] at hv
  omega

/-- The map obtained by attaching the two-edge pair path. -/
def PairChordSelectedRows.joinedMap
    (rotation : Equiv.Perm (Dart base)) : MapCode :=
  let host := toMapCode base rotation
  host.pairChordJoinedMap (sites.firstCorner rotation)
    (sites.secondCorner rotation)

/-- In the joined map, the rotation sends the dart of the first corner to the dart of the first
    chord edge. -/
theorem PairChordSelectedRows.joinedMap_firstCorner_table
    (rotation : Equiv.Perm (Dart base))
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * sites.firstEdge.val]? =
      some (2 * (pairChordFirstEdge base).val) := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_firstOld
    (toMapCode_wellFormed base rotation) first second
    (sites.firstCorner_ne_secondCorner rotation hleft)
  have hindex : 2 * sites.firstEdge.val <
      (sites.joinedMap rotation).dartCount := by
    change 2 * sites.firstEdge.val < base.edgeCount * 2 + 4
    omega
  rw [show (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * sites.firstEdge.val]? =
      some ((sites.joinedMap rotation).rotation
        ⟨2 * sites.firstEdge.val, hindex⟩).val from by
    simp [markerMapNumericTables, hindex]]
  change some ((host.pairChordJoinedMap first second).rotation
    ⟨2 * sites.firstEdge.val, hindex⟩).val = _
  have hrank : (⟨2 * sites.firstEdge.val, hindex⟩ :
      Fin (host.pairChordJoinedMap first second).dartCount) =
      host.pairChordLiftOldDart first := Fin.ext rfl
  rw [hrank, hjoin]
  have hval : (host.pairChordFirstLeafDart).val =
      2 * (pairChordFirstEdge base).val := by
    change (Fin.natAdd (base.edgeCount * 2) (0 : Fin 4)).val =
      2 * (Fin.natAdd base.edgeCount (0 : Fin 2)).val
    simp [Nat.mul_comm]
  exact congrArg some hval


/-- In the joined map, the rotation sends the dart of the second corner to the dart of the second
    chord edge. -/
theorem PairChordSelectedRows.joinedMap_secondCorner_table
    (rotation : Equiv.Perm (Dart base))
 :
    (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * sites.secondEdge.val]? =
      some (2 * (pairChordSecondEdge base).val) := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_secondOld
    (toMapCode_wellFormed base rotation) first second

  have hindex : 2 * sites.secondEdge.val <
      (sites.joinedMap rotation).dartCount := by
    change 2 * sites.secondEdge.val < base.edgeCount * 2 + 4
    omega
  rw [show (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * sites.secondEdge.val]? =
      some ((sites.joinedMap rotation).rotation
        ⟨2 * sites.secondEdge.val, hindex⟩).val from by
    simp [markerMapNumericTables, hindex]]
  change some ((host.pairChordJoinedMap first second).rotation
    ⟨2 * sites.secondEdge.val, hindex⟩).val = _
  have hrank : (⟨2 * sites.secondEdge.val, hindex⟩ :
      Fin (host.pairChordJoinedMap first second).dartCount) =
      host.pairChordLiftOldDart second := Fin.ext rfl
  rw [hrank, hjoin]
  have hval : (host.pairChordSecondLeafDart).val =
      2 * (pairChordSecondEdge base).val := by
    change (Fin.natAdd (base.edgeCount * 2) (2 : Fin 4)).val =
      2 * (Fin.natAdd base.edgeCount (1 : Fin 2)).val
    simp [Nat.add_mul, Nat.mul_comm]
  exact congrArg some hval

private theorem mapRotationLookup (map : MapCode)
    (dart : Fin map.dartCount) :
    (markerMapNumericTables map).1[dart.val]? =
      some (map.rotation dart).val := by
  simp [markerMapNumericTables, dart.isLt]

/-- In the joined map, the rotation sends the dart of the first chord edge to the dart of the edge
    after the first port in the first row. -/
theorem PairChordSelectedRows.joinedMap_firstLeaf_table
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation) :
    (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * (pairChordFirstEdge base).val]? =
      some (2 * ((base.left.get sites.firstRow).nextPort sites.firstPort).val) := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_firstLeaf
    (toMapCode_wellFormed base rotation) first second
  have hindex : 2 * (pairChordFirstEdge base).val <
      (sites.joinedMap rotation).dartCount := by
    change 2 * base.edgeCount < base.edgeCount * 2 + 4
    omega
  have hlookup := mapRotationLookup (sites.joinedMap rotation)
    ⟨2 * (pairChordFirstEdge base).val, hindex⟩
  have hrank : (⟨2 * (pairChordFirstEdge base).val, hindex⟩ :
      Fin (host.pairChordJoinedMap first second).dartCount) =
      host.pairChordFirstLeafDart := by
    apply Fin.ext
    change 2 * base.edgeCount =
      (Fin.natAdd (base.edgeCount * 2) (0 : Fin 4)).val
    simp [Nat.mul_comm]
  have hrot : (host.pairChordJoinedMap first second).rotation
      (⟨2 * (pairChordFirstEdge base).val, hindex⟩ :
        Fin (host.pairChordJoinedMap first second).dartCount) =
        host.pairChordLiftOldDart (host.rotation first) := by
    rw [hrank]
    exact hjoin
  have hbase := markerMapNumericTables_toMapCode_left_port
    base rotation hrotation sites.firstRow sites.firstPort
  have hbaseLookup := mapRotationLookup host first
  change (markerMapNumericTables host).1[2 * sites.firstEdge.val]? =
    some (host.rotation first).val at hbaseLookup
  have hhost : (host.rotation first).val =
      2 * ((base.left.get sites.firstRow).nextPort sites.firstPort).val :=
    Option.some.inj (hbaseLookup.symm.trans hbase)
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[
      2 * (pairChordFirstEdge base).val]? =
      some ((host.pairChordJoinedMap first second).rotation
        (⟨2 * (pairChordFirstEdge base).val, hindex⟩ :
          Fin (host.pairChordJoinedMap first second).dartCount)).val at hlookup
  have hsource : (host.pairChordLiftOldDart (host.rotation first)).val =
      (host.rotation first).val := rfl
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[_]? = _
  simpa only [hrot, hsource, hhost] using hlookup


/-- In the joined map, the rotation sends the dart of the second chord edge to the dart of the edge
    after the second port in the second row. -/
theorem PairChordSelectedRows.joinedMap_secondLeaf_table
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * (pairChordSecondEdge base).val]? =
      some (2 * ((base.left.get sites.secondRow).nextPort sites.secondPort).val) := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_secondLeaf
    (toMapCode_wellFormed base rotation) first second
    (sites.firstCorner_ne_secondCorner rotation hleft)
  have hindex : 2 * (pairChordSecondEdge base).val <
      (sites.joinedMap rotation).dartCount := by
    change 2 * (base.edgeCount + 1) < base.edgeCount * 2 + 4
    omega
  have hlookup := mapRotationLookup (sites.joinedMap rotation)
    ⟨2 * (pairChordSecondEdge base).val, hindex⟩
  have hrank : (⟨2 * (pairChordSecondEdge base).val, hindex⟩ :
      Fin (host.pairChordJoinedMap first second).dartCount) =
      host.pairChordSecondLeafDart := by
    apply Fin.ext
    change 2 * (base.edgeCount + 1) =
      (Fin.natAdd (base.edgeCount * 2) (2 : Fin 4)).val
    simp [Nat.add_mul, Nat.mul_comm]
  have hrot : (host.pairChordJoinedMap first second).rotation
      (⟨2 * (pairChordSecondEdge base).val, hindex⟩ :
        Fin (host.pairChordJoinedMap first second).dartCount) =
        host.pairChordLiftOldDart (host.rotation second) := by
    rw [hrank]
    exact hjoin
  have hbase := markerMapNumericTables_toMapCode_left_port
    base rotation hrotation sites.secondRow sites.secondPort
  have hbaseLookup := mapRotationLookup host second
  change (markerMapNumericTables host).1[2 * sites.secondEdge.val]? =
    some (host.rotation second).val at hbaseLookup
  have hhost : (host.rotation second).val =
      2 * ((base.left.get sites.secondRow).nextPort sites.secondPort).val :=
    Option.some.inj (hbaseLookup.symm.trans hbase)
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[
      2 * (pairChordSecondEdge base).val]? =
      some ((host.pairChordJoinedMap first second).rotation
        (⟨2 * (pairChordSecondEdge base).val, hindex⟩ :
          Fin (host.pairChordJoinedMap first second).dartCount)).val at hlookup
  have hsource : (host.pairChordLiftOldDart (host.rotation second)).val =
      (host.rotation second).val := rfl
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[_]? = _
  simpa only [hrot, hsource, hhost] using hlookup

/-- In the joined map, the right dart of the first chord edge rotates to the right dart of the
    second chord edge. -/
theorem PairChordSelectedRows.joinedMap_firstRight_table
    (rotation : Equiv.Perm (Dart base)) :
    (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * (pairChordFirstEdge base).val + 1]? =
      some (2 * (pairChordSecondEdge base).val + 1) := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_pathInterior
    (toMapCode_wellFormed base rotation) first second
    (⟨1, by decide⟩ : Fin MapCode.pairChordPath.dartCount) (by decide) (by decide)
  have hindex : 2 * (pairChordFirstEdge base).val + 1 <
      (sites.joinedMap rotation).dartCount := by
    change 2 * base.edgeCount + 1 < base.edgeCount * 2 + 4
    omega
  have hlookup := mapRotationLookup (sites.joinedMap rotation)
    ⟨2 * (pairChordFirstEdge base).val + 1, hindex⟩
  have hrank : (⟨2 * (pairChordFirstEdge base).val + 1, hindex⟩ :
      Fin (host.pairChordJoinedMap first second).dartCount) =
      host.pairChordLiftPathDart (⟨1, by decide⟩ : Fin MapCode.pairChordPath.dartCount) := by
    apply Fin.ext
    change 2 * base.edgeCount + 1 =
      (Fin.natAdd (base.edgeCount * 2) (1 : Fin 4)).val
    simp [Nat.mul_comm]
  have hrot : (host.pairChordJoinedMap first second).rotation
      (⟨2 * (pairChordFirstEdge base).val + 1, hindex⟩ :
        Fin (host.pairChordJoinedMap first second).dartCount) =
        host.pairChordLiftPathDart (⟨3, by decide⟩ : Fin MapCode.pairChordPath.dartCount) := by
    rw [hrank, hjoin]
    rfl
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[
      2 * (pairChordFirstEdge base).val + 1]? =
      some ((host.pairChordJoinedMap first second).rotation
        (⟨2 * (pairChordFirstEdge base).val + 1, hindex⟩ :
          Fin (host.pairChordJoinedMap first second).dartCount)).val at hlookup
  have hval : (host.pairChordLiftPathDart
      (⟨3, by decide⟩ : Fin MapCode.pairChordPath.dartCount)).val =
      2 * (pairChordSecondEdge base).val + 1 := by
    change (Fin.natAdd (base.edgeCount * 2) (3 : Fin 4)).val =
      2 * (Fin.natAdd base.edgeCount (1 : Fin 2)).val + 1
    simp [Nat.add_mul, Nat.mul_comm]
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[_]? = _
  simpa only [hrot, hval] using hlookup


/-- In the joined map, the right dart of the second chord edge rotates to the right dart of the
    first chord edge. -/
theorem PairChordSelectedRows.joinedMap_secondRight_table
    (rotation : Equiv.Perm (Dart base)) :
    (markerMapNumericTables (sites.joinedMap rotation)).1[
      2 * (pairChordSecondEdge base).val + 1]? =
      some (2 * (pairChordFirstEdge base).val + 1) := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_pathInterior
    (toMapCode_wellFormed base rotation) first second
    (⟨3, by decide⟩ : Fin MapCode.pairChordPath.dartCount) (by decide) (by decide)
  have hindex : 2 * (pairChordSecondEdge base).val + 1 <
      (sites.joinedMap rotation).dartCount := by
    change 2 * (base.edgeCount + 1) + 1 < base.edgeCount * 2 + 4
    omega
  have hlookup := mapRotationLookup (sites.joinedMap rotation)
    ⟨2 * (pairChordSecondEdge base).val + 1, hindex⟩
  have hrank : (⟨2 * (pairChordSecondEdge base).val + 1, hindex⟩ :
      Fin (host.pairChordJoinedMap first second).dartCount) =
      host.pairChordLiftPathDart (⟨3, by decide⟩ : Fin MapCode.pairChordPath.dartCount) := by
    apply Fin.ext
    change 2 * (base.edgeCount + 1) + 1 =
      (Fin.natAdd (base.edgeCount * 2) (3 : Fin 4)).val
    simp [Nat.add_mul, Nat.mul_comm]
  have hrot : (host.pairChordJoinedMap first second).rotation
      (⟨2 * (pairChordSecondEdge base).val + 1, hindex⟩ :
        Fin (host.pairChordJoinedMap first second).dartCount) =
        host.pairChordLiftPathDart (⟨1, by decide⟩ : Fin MapCode.pairChordPath.dartCount) := by
    rw [hrank, hjoin]
    rfl
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[
      2 * (pairChordSecondEdge base).val + 1]? =
      some ((host.pairChordJoinedMap first second).rotation
        (⟨2 * (pairChordSecondEdge base).val + 1, hindex⟩ :
          Fin (host.pairChordJoinedMap first second).dartCount)).val at hlookup
  have hval : (host.pairChordLiftPathDart
      (⟨1, by decide⟩ : Fin MapCode.pairChordPath.dartCount)).val =
      2 * (pairChordFirstEdge base).val + 1 := by
    change (Fin.natAdd (base.edgeCount * 2) (1 : Fin 4)).val =
      2 * (Fin.natAdd base.edgeCount (0 : Fin 2)).val + 1
    simp [Nat.mul_comm]
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[_]? = _
  simpa only [hrot, hval] using hlookup

/-- If the target rotation matches the raw code and every edge occurs exactly once among the left
    ports, then the map code of the target rotation and the joined map have the same first-table
    entry at position twice the first selected edge. -/
theorem PairChordSelectedRows.changed_first_corner_rotation
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htarget : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * sites.firstEdge.val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * sites.firstEdge.val]? := by
  simpa [pairChordOldEdge] using
    (sites.first_map_rotation targetRotation htarget).trans
      (sites.joinedMap_firstCorner_table baseRotation hleft).symm

/-- If the target rotation matches the raw code, then the map code of the target rotation and the
    joined map have the same first-table entry at position twice the second selected edge. -/
theorem PairChordSelectedRows.changed_second_corner_rotation
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htarget : RotationMatches sites.rawCode targetRotation) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * sites.secondEdge.val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * sites.secondEdge.val]? := by
  simpa [pairChordOldEdge] using
    (sites.second_map_rotation targetRotation htarget).trans
      (sites.joinedMap_secondCorner_table baseRotation).symm

/-- If the base and target rotations match their codes, then the map code of the target rotation
    and the joined map have the same first-table entry at position twice the first pair-chord edge. -/
theorem PairChordSelectedRows.changed_first_leaf_rotation
    (baseRotation : Equiv.Perm (Dart base))
    (hbase : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htarget : RotationMatches sites.rawCode targetRotation) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * (pairChordFirstEdge base).val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * (pairChordFirstEdge base).val]? := by
  rw [sites.first_new_map_rotation targetRotation htarget,
    sites.joinedMap_firstLeaf_table baseRotation hbase]
  rfl

/-- If the base and target rotations match their codes and every edge occurs exactly once among the
    left ports, then the map code of the target rotation and the joined map have the same
    first-table entry at position twice the second pair-chord edge. -/
theorem PairChordSelectedRows.changed_second_leaf_rotation
    (baseRotation : Equiv.Perm (Dart base))
    (hbase : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htarget : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * (pairChordSecondEdge base).val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * (pairChordSecondEdge base).val]? := by
  rw [sites.second_new_map_rotation targetRotation htarget,
    sites.joinedMap_secondLeaf_table baseRotation hbase hleft]
  rfl

/-- At the right dart of the first chord edge, the target map's rotation table agrees with that of
    the joined map. -/
theorem PairChordSelectedRows.changed_first_right_rotation
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htarget : RotationMatches sites.rawCode targetRotation) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * (pairChordFirstEdge base).val + 1]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * (pairChordFirstEdge base).val + 1]? := by
  rw [sites.pair_right_first_rotation targetRotation htarget,
    sites.joinedMap_firstRight_table baseRotation]

/-- At the right dart of the second chord edge, the target map's rotation table agrees with that of
    the joined map. -/
theorem PairChordSelectedRows.changed_second_right_rotation
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htarget : RotationMatches sites.rawCode targetRotation) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * (pairChordSecondEdge base).val + 1]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * (pairChordSecondEdge base).val + 1]? := by
  rw [sites.pair_right_second_rotation targetRotation htarget,
    sites.joinedMap_secondRight_table baseRotation]

end SymPlGH.Bridge
