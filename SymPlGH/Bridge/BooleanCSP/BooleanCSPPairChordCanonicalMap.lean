module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordChangedRotation

/-!
# Canonical finite-map equality for one pair chord

For a unit-incidence base code and two selected positions in distinct
left rows, inserting two edges and a binary right row gives exactly
the map obtained by joining a two-edge path at those corners.
The statement is local to one chord and does not assert a global
pairing schedule or a source-to-source reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Source

private theorem mapRotationLookup (map : MapCode)
    (dart : Fin map.dartCount) :
    (markerMapNumericTables map).1[dart.val]? =
      some (map.rotation dart).val := by
  simp [markerMapNumericTables, dart.isLt]

/-- The joined map keeps the rotation entries of other old darts. -/
theorem PairChordSelectedRows.joinedMap_otherOld_table
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart base))
    (dart : Fin (toMapCode base rotation).dartCount)
    (hfirst : dart ≠ sites.firstCorner rotation)
    (hsecond : dart ≠ sites.secondCorner rotation) :
    (markerMapNumericTables (sites.joinedMap rotation)).1[dart.val]? =
    (markerMapNumericTables (toMapCode base rotation)).1[dart.val]? := by
  let host := toMapCode base rotation
  let first := sites.firstCorner rotation
  let second := sites.secondCorner rotation
  have hjoin := host.pairChordJoinedMap_otherOld
    (toMapCode_wellFormed base rotation) first second dart hfirst hsecond
  have hjoinedLookup := mapRotationLookup (sites.joinedMap rotation)
    (host.pairChordLiftOldDart dart)
  have hbaseLookup := mapRotationLookup host dart
  change (markerMapNumericTables (host.pairChordJoinedMap first second)).1[
    dart.val]? = some ((host.pairChordJoinedMap first second).rotation
      (host.pairChordLiftOldDart dart)).val at hjoinedLookup
  rw [hjoin] at hjoinedLookup
  have hval : (host.pairChordLiftOldDart (host.rotation dart)).val =
    (host.rotation dart).val := rfl
  rw [hval] at hjoinedLookup
  exact hjoinedLookup.trans hbaseLookup.symm

/-- The rotation of an old right dart is unchanged in the target map. -/
theorem PairChordSelectedRows.unchanged_old_right_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.right.get row).ports.get port).val + 1]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * ((base.right.get row).ports.get port).val + 1]? := by
  let edge := (base.right.get row).ports.get port
  let dart : Fin (toMapCode base baseRotation).dartCount :=
    ⟨2 * edge.val + 1, by change 2 * edge.val + 1 < base.edgeCount * 2; omega⟩
  have hfirst : dart ≠ sites.firstCorner baseRotation := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [dart, PairChordSelectedRows.firstCorner] at hv
    omega
  have hsecond : dart ≠ sites.secondCorner baseRotation := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [dart, PairChordSelectedRows.secondCorner] at hv
    omega
  have hraw := sites.oldRightRotation_atPort baseRotation hbaseRotation
    targetRotation htargetRotation row port
  have hjoin := sites.joinedMap_otherOld_table baseRotation dart hfirst hsecond
  exact hraw.trans hjoin.symm

private theorem leftPort_edge_ne_of_ne
    {base : RawCode}
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    {p q : RowPort base.left} (hpq : p ≠ q) :
    edgeAt base.left p ≠ edgeAt base.left q := by
  intro heq
  exact hpq ((edgeAt_bijective base.left hleft).1 heq)

private theorem leftRowPort_ne_of_row_ne
    {base : RawCode} {i j : Fin base.left.length}
    (hi : i ≠ j)
    (p : Fin (base.left.get i).ports.length)
    (q : Fin (base.left.get j).ports.length) :
    (⟨i, p⟩ : RowPort base.left) ≠ ⟨j, q⟩ := by
  intro h
  exact hi (congrArg Sigma.fst h)

private theorem leftRowPort_ne_of_port_ne
    {base : RawCode} {i : Fin base.left.length}
    {p q : Fin (base.left.get i).ports.length}
    (hpq : p ≠ q) :
    (⟨i, p⟩ : RowPort base.left) ≠ ⟨i, q⟩ := by
  intro h
  exact hpq (by simpa using h)

private theorem unchangedOldLeftRotation_atPort
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (position : RowPort base.left)
    (hfirstPort : position ≠ ⟨sites.firstRow, sites.firstPort⟩)
    (hsecondPort : position ≠ ⟨sites.secondRow, sites.secondPort⟩)
    (hraw :
      (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
        2 * (edgeAt base.left position).val]? =
      (markerMapNumericTables (toMapCode base baseRotation)).1[
        2 * (edgeAt base.left position).val]?) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * (edgeAt base.left position).val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * (edgeAt base.left position).val]? := by
  have hfirstEdge : edgeAt base.left position ≠ sites.firstEdge :=
    leftPort_edge_ne_of_ne hleft hfirstPort
  have hsecondEdge : edgeAt base.left position ≠ sites.secondEdge :=
    leftPort_edge_ne_of_ne hleft hsecondPort
  let edge := edgeAt base.left position
  let dart : Fin (toMapCode base baseRotation).dartCount :=
    ⟨2 * edge.val, by change 2 * edge.val < base.edgeCount * 2; omega⟩
  have hfirstDart : dart ≠ sites.firstCorner baseRotation := by
    intro h
    apply hfirstEdge
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [dart, PairChordSelectedRows.firstCorner] at hv
    omega
  have hsecondDart : dart ≠ sites.secondCorner baseRotation := by
    intro h
    apply hsecondEdge
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [dart, PairChordSelectedRows.secondCorner] at hv
    omega
  exact hraw.trans
    (sites.joinedMap_otherOld_table baseRotation dart hfirstDart hsecondDart).symm

/-- The rotation of a left dart in an unselected row is unchanged in the target map. -/
theorem PairChordSelectedRows.unchanged_other_left_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow)
    (hsecond : row ≠ sites.secondRow)
    (port : Fin (base.left.get row).ports.length) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.left.get row).ports.get port).val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * ((base.left.get row).ports.get port).val]? := by
  exact unchangedOldLeftRotation_atPort sites baseRotation targetRotation hleft
    ⟨row, port⟩
    (leftRowPort_ne_of_row_ne hfirst port sites.firstPort)
    (leftRowPort_ne_of_row_ne hsecond port sites.secondPort)
    (sites.otherLeftRotation_atPort baseRotation hbaseRotation
      targetRotation htargetRotation row hfirst hsecond port)

/-- The rotation of a non-anchor dart of the first selected row is unchanged in the target map. -/
theorem PairChordSelectedRows.unchanged_first_row_nonanchor_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (port : Fin (base.left.get sites.firstRow).ports.length)
    (hneq : port ≠ sites.firstPort) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.left.get sites.firstRow).ports.get port).val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * ((base.left.get sites.firstRow).ports.get port).val]? := by
  exact unchangedOldLeftRotation_atPort sites baseRotation targetRotation hleft
    ⟨sites.firstRow, port⟩
    (leftRowPort_ne_of_port_ne hneq)
    (leftRowPort_ne_of_row_ne sites.differentRows port sites.secondPort)
    (sites.firstOldRotation_nonanchor baseRotation hbaseRotation
      targetRotation htargetRotation port hneq)

/-- The rotation of a non-anchor dart of the second selected row is unchanged in the target map. -/
theorem PairChordSelectedRows.unchanged_second_row_nonanchor_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (port : Fin (base.left.get sites.secondRow).ports.length)
    (hneq : port ≠ sites.secondPort) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * ((base.left.get sites.secondRow).ports.get port).val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * ((base.left.get sites.secondRow).ports.get port).val]? := by
  exact unchangedOldLeftRotation_atPort sites baseRotation targetRotation hleft
    ⟨sites.secondRow, port⟩
    (leftRowPort_ne_of_row_ne sites.differentRows.symm port sites.firstPort)
    (leftRowPort_ne_of_port_ne hneq)
    (sites.secondOldRotation_nonanchor baseRotation hbaseRotation
      targetRotation htargetRotation port hneq)

/-- The target map and the joined map agree on old left darts. -/
theorem PairChordSelectedRows.all_old_left_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin base.edgeCount) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * edge.val]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * edge.val]? := by
  let position := (sidePortEquiv base.left hleft).symm edge
  have hposition : edgeAt base.left position = edge :=
    (sidePortEquiv base.left hleft).apply_symm_apply edge
  rcases position with ⟨row, port⟩
  change (base.left.get row).ports.get port = edge at hposition
  rw [← hposition]
  by_cases hfirst : row = sites.firstRow
  · subst row
    by_cases hp : port = sites.firstPort
    · subst port
      exact sites.changed_first_corner_rotation baseRotation targetRotation
        htargetRotation hleft
    · exact sites.unchanged_first_row_nonanchor_rotation baseRotation
        hbaseRotation targetRotation htargetRotation hleft port hp
  · by_cases hsecond : row = sites.secondRow
    · subst row
      by_cases hp : port = sites.secondPort
      · subst port
        exact sites.changed_second_corner_rotation baseRotation targetRotation
          htargetRotation
      · exact sites.unchanged_second_row_nonanchor_rotation baseRotation
          hbaseRotation targetRotation htargetRotation hleft port hp
    · exact sites.unchanged_other_left_rotation baseRotation hbaseRotation
        targetRotation htargetRotation hleft row hfirst hsecond port

/-- The target map and the joined map agree on old right darts. -/
theorem PairChordSelectedRows.all_old_right_rotation
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin base.edgeCount) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[
      2 * edge.val + 1]? =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1[
      2 * edge.val + 1]? := by
  let position := (sidePortEquiv base.right hright).symm edge
  have hposition : edgeAt base.right position = edge :=
    (sidePortEquiv base.right hright).apply_symm_apply edge
  rcases position with ⟨row, port⟩
  change (base.right.get row).ports.get port = edge at hposition
  rw [← hposition]
  exact sites.unchanged_old_right_rotation baseRotation hbaseRotation
    targetRotation htargetRotation row port

/-- The target map and the joined map have the same number of darts. -/
theorem PairChordSelectedRows.joinedMap_dartCount
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode)) :
    (toMapCode sites.rawCode targetRotation).dartCount =
      (sites.joinedMap baseRotation).dartCount := by
  change (base.edgeCount + 2) * 2 = base.edgeCount * 2 + 4
  omega

/-- The target map and the joined map have the same rotation table. -/
theorem PairChordSelectedRows.rotationTables_eq_joinedMap
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1 =
    (markerMapNumericTables (sites.joinedMap baseRotation)).1 := by
  apply List.ext_getElem
  · simpa only [markerMapNumericTables, List.length_ofFn] using
      sites.joinedMap_dartCount baseRotation targetRotation
  · intro index htargetIndex hjoinedIndex
    have hopt :
        (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).1[index]? =
        (markerMapNumericTables (sites.joinedMap baseRotation)).1[index]? := by
      by_cases hold : index < base.edgeCount * 2
      · by_cases heven : index % 2 = 0
        · let edge : Fin base.edgeCount := ⟨index / 2, by omega⟩
          have hindex : index = 2 * edge.val := by dsimp [edge]; omega
          rw [hindex]
          exact sites.all_old_left_rotation baseRotation hbaseRotation
            targetRotation htargetRotation hleft edge
        · let edge : Fin base.edgeCount := ⟨index / 2, by omega⟩
          have hindex : index = 2 * edge.val + 1 := by
            dsimp [edge]
            omega
          rw [hindex]
          exact sites.all_old_right_rotation baseRotation hbaseRotation
            targetRotation htargetRotation hright edge
      · have htop : index < base.edgeCount * 2 + 4 := by
          have hlen : (markerMapNumericTables (sites.joinedMap baseRotation)).1.length =
              (sites.joinedMap baseRotation).dartCount := by
            simp [markerMapNumericTables]
          rw [hlen] at hjoinedIndex
          change index < base.edgeCount * 2 + 4 at hjoinedIndex
          exact hjoinedIndex
        have hFirstLeft : 2 * (pairChordFirstEdge base).val =
            base.edgeCount * 2 := by
          simp [pairChordFirstEdge, Nat.mul_comm]
        have hFirstRight : 2 * (pairChordFirstEdge base).val + 1 =
            base.edgeCount * 2 + 1 := by omega
        have hSecondLeft : 2 * (pairChordSecondEdge base).val =
            base.edgeCount * 2 + 2 := by
          simp [pairChordSecondEdge, Nat.add_mul, Nat.mul_comm]
        have hSecondRight : 2 * (pairChordSecondEdge base).val + 1 =
            base.edgeCount * 2 + 3 := by omega
        by_cases h0 : index = base.edgeCount * 2
        · subst index
          have h := sites.changed_first_leaf_rotation baseRotation hbaseRotation
            targetRotation htargetRotation
          rw [hFirstLeft] at h
          exact h
        · by_cases h1 : index = base.edgeCount * 2 + 1
          · subst index
            have h := sites.changed_first_right_rotation baseRotation
              targetRotation htargetRotation
            rw [hFirstRight] at h
            exact h
          · by_cases h2 : index = base.edgeCount * 2 + 2
            · subst index
              have h := sites.changed_second_leaf_rotation baseRotation hbaseRotation
                targetRotation htargetRotation hleft
              rw [hSecondLeft] at h
              exact h
            · have h3 : index = base.edgeCount * 2 + 3 := by omega
              subst index
              have h := sites.changed_second_right_rotation baseRotation
                targetRotation htargetRotation
              rw [hSecondRight] at h
              exact h
    rw [List.getElem?_eq_getElem htargetIndex,
      List.getElem?_eq_getElem hjoinedIndex] at hopt
    exact Option.some.inj hopt

/-- The pairing table of the joined map extends that of the base map. -/
theorem PairChordSelectedRows.joinedMap_pairingTable_append
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart base)) :
    (markerMapNumericTables (sites.joinedMap rotation)).2 =
      (markerMapNumericTables (toMapCode base rotation)).2 ++
        [base.edgeCount * 2 + 1, base.edgeCount * 2,
         base.edgeCount * 2 + 3, base.edgeCount * 2 + 2] := by
  let host := toMapCode base rotation
  change List.ofFn (fun dart : Fin (host.dartCount + MapCode.pairChordPath.dartCount) =>
      ((host.disjointSum MapCode.pairChordPath).pairing dart).val) =
    (markerMapNumericTables host).2 ++
      [base.edgeCount * 2 + 1, base.edgeCount * 2,
       base.edgeCount * 2 + 3, base.edgeCount * 2 + 2]
  rw [List.ofFn_add]
  congr 1
  · apply List.ofFn_inj.mpr
    funext dart
    have hcast : (Fin.castLE (by omega)
        (dart : Fin host.dartCount) :
        Fin (host.dartCount + MapCode.pairChordPath.dartCount)) =
        finSumFinEquiv (Sum.inl dart) := Fin.ext rfl
    rw [hcast, host.disjointSum_pairing_left]
    rfl
  · apply List.ext_getElem
    · simp [MapCode.pairChordPath]
    · intro index hleft hright
      have hindex : index < 4 := by simpa [MapCode.pairChordPath] using hleft
      interval_cases index <;>
        simp [MapCode.pairChordPath, MapCode.disjointSum,
          MapCode.sumAction, finSumFinEquiv,
          host, toMapCode]

/-- The target map and the joined map have the same pairing table. -/
theorem PairChordSelectedRows.pairingTables_eq_joinedMap
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).2 =
    (markerMapNumericTables (sites.joinedMap baseRotation)).2 := by
  have htargetLeft := sites.leftIncidence hleft
  have htargetPhysical := numericRawPairingTable_eq_toMapCode
    sites.rawCode targetRotation htargetLeft
  change numericRawPairingTable sites.rawCode.toNumeric =
    (markerMapNumericTables (toMapCode sites.rawCode targetRotation)).2
      at htargetPhysical
  rw [numericRawPairingTable_eq_edgeFlipTable sites.rawCode htargetLeft]
    at htargetPhysical
  have hbasePhysical := numericRawPairingTable_eq_toMapCode
    base baseRotation hleft
  change numericRawPairingTable base.toNumeric =
    (markerMapNumericTables (toMapCode base baseRotation)).2
      at hbasePhysical
  rw [numericRawPairingTable_eq_edgeFlipTable base hleft] at hbasePhysical
  rw [htargetPhysical.symm, sites.joinedMap_pairingTable_append,
    hbasePhysical.symm]
  change edgeFlipTable (base.edgeCount + 2) =
    edgeFlipTable base.edgeCount ++
      [base.edgeCount * 2 + 1, base.edgeCount * 2,
       base.edgeCount * 2 + 3, base.edgeCount * 2 + 2]
  rw [edgeFlipTable_add]
  simp [List.range_succ, Nat.mul_comm]

/-- The canonical map of the target code is the joined map. -/
theorem PairChordSelectedRows.rawCanonicalMap_eq_joinedMap
    {base : RawCode} (sites : PairChordSelectedRows base)
    (baseRotation : Equiv.Perm (Dart base))
    (hbaseRotation : RotationMatches base baseRotation)
    (targetRotation : Equiv.Perm (Dart sites.rawCode))
    (htargetRotation : RotationMatches sites.rawCode targetRotation)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    toMapCode sites.rawCode targetRotation =
      sites.joinedMap baseRotation := by
  apply mapCode_eq_of_markerMapNumericTables
  · exact sites.joinedMap_dartCount baseRotation targetRotation
  · apply Prod.ext
    · exact sites.rotationTables_eq_joinedMap baseRotation hbaseRotation
        targetRotation htargetRotation hleft hright
    · exact sites.pairingTables_eq_joinedMap baseRotation targetRotation hleft

/-- The canonical map of the pair chord code is the joined canonical map. -/
theorem PairChordSelectedRows.rawCanonicalMap_eq_joinedCanonical
    {base : RawCode} (sites : PairChordSelectedRows base)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    toMapCode sites.rawCode
      (canonicalRotation sites.rawCode
        (sites.leftIncidence hleft) (sites.rightIncidence hright)) =
      sites.joinedMap (canonicalRotation base hleft hright) := by
  exact sites.rawCanonicalMap_eq_joinedMap
    (canonicalRotation base hleft hright)
    (canonicalRotation_matches base hleft hright)
    (canonicalRotation sites.rawCode
      (sites.leftIncidence hleft) (sites.rightIncidence hright))
    (canonicalRotation_matches sites.rawCode
      (sites.leftIncidence hleft) (sites.rightIncidence hright))
    hleft hright

end SymPlGH.Bridge
