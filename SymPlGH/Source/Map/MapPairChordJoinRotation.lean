module

public import SymPlGH.Source.Map.MapPairChordPath
public import SymPlGH.Source.Map.MapJoinRotationFixed

/-!
# Rotation of a two-edge path attached at two host corners

The joined map changes six rotation entries: two selected host darts
and four path darts. Every other host dart keeps its old successor.
The two interior path darts retain their degree-two rotation.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- Attach the two path leaves at two named host corners. -/
def pairChordJoinedMap (host : MapCode)
    (first second : Fin host.dartCount) : MapCode :=
  let summed := host.disjointSum pairChordPath
  let firstOld := finSumFinEquiv (Sum.inl first)
  let firstLeaf := finSumFinEquiv (Sum.inr pairChordPath.firstLeaf)
  let secondOld := finSumFinEquiv (Sum.inl second)
  let secondLeaf := finSumFinEquiv (Sum.inr pairChordPath.secondLeaf)
  (summed.joinVertexCorners firstOld firstLeaf).joinVertexCorners
    secondOld secondLeaf

/-- Include an old host dart in the joined map numbering. -/
def pairChordLiftOldDart (host : MapCode) (dart : Fin host.dartCount) :
    Fin (host.disjointSum pairChordPath).dartCount :=
  finSumFinEquiv (Sum.inl dart)

/-- Include a path dart in the joined map numbering. -/
def pairChordLiftPathDart (host : MapCode)
    (dart : Fin pairChordPath.dartCount) :
    Fin (host.disjointSum pairChordPath).dartCount :=
  finSumFinEquiv (Sum.inr dart)

/-- The first path leaf in the joined map numbering. -/
def pairChordFirstLeafDart (host : MapCode) :
    Fin (host.disjointSum pairChordPath).dartCount :=
  finSumFinEquiv (Sum.inr pairChordPath.firstLeaf)

/-- The second path leaf in the joined map numbering. -/
def pairChordSecondLeafDart (host : MapCode) :
    Fin (host.disjointSum pairChordPath).dartCount :=
  finSumFinEquiv (Sum.inr pairChordPath.secondLeaf)

/-- In the pair chord joined map, the first host dart rotates to the first leaf. -/
theorem pairChordJoinedMap_firstOld (host : MapCode)
    (hwell : host.WellFormed)
    (first second : Fin host.dartCount)
    (hdistinct : first ≠ second) :
    (host.pairChordJoinedMap first second).rotation
      (host.pairChordLiftOldDart first) =
        host.pairChordFirstLeafDart := by
  let summed := host.disjointSum pairChordPath
  let a := host.pairChordLiftOldDart first
  let b := host.pairChordFirstLeafDart
  let c := host.pairChordLiftOldDart second
  let d := host.pairChordSecondLeafDart
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed pairChordPath hwell pairChordPath_isPlanar.1
  have hfirst : (summed.joinVertexCorners a b).rotation a = b := by
    change Equiv.swap (summed.rotation a) (summed.rotation b)
      (summed.rotation a) = b
    have hb : summed.rotation b = b := by
      change (host.disjointSum pairChordPath).rotation
        (finSumFinEquiv (Sum.inr pairChordPath.firstLeaf)) = _
      rw [host.disjointSum_rotation_right]
      rfl
    rw [hb]
    exact Equiv.swap_apply_left _ _
  have hac : a ≠ c := by
    intro h
    exact hdistinct (Sum.inl.inj (finSumFinEquiv.injective h))
  have had : a ≠ d := by
    intro h
    exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
  change ((summed.joinVertexCorners a b).joinVertexCorners c d).rotation a = b
  rw [(summed.joinVertexCorners a b).joinVertexCorners_rotation_eq_of_ne
    (summed.joinVertexCorners_wellFormed hsum a b) c d a hac had]
  exact hfirst

/-- In the pair chord joined map, the second host dart rotates to the second leaf. -/
theorem pairChordJoinedMap_secondOld (host : MapCode)
    (hwell : host.WellFormed)
    (first second : Fin host.dartCount) :
    (host.pairChordJoinedMap first second).rotation
      (host.pairChordLiftOldDart second) =
        host.pairChordSecondLeafDart := by
  let summed := host.disjointSum pairChordPath
  let a := host.pairChordLiftOldDart first
  let b := host.pairChordFirstLeafDart
  let c := host.pairChordLiftOldDart second
  let d := host.pairChordSecondLeafDart
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed pairChordPath hwell pairChordPath_isPlanar.1
  have hda : d ≠ a := by
    intro h
    exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
  have hdb : d ≠ b := by
    intro h
    exact pairChordPath_leaves_distinct
      (Sum.inr.inj (finSumFinEquiv.injective h))
  have hd : (summed.joinVertexCorners a b).rotation d = d := by
    rw [summed.joinVertexCorners_rotation_eq_of_ne hsum a b d hda hdb]
    change (host.disjointSum pairChordPath).rotation
      (finSumFinEquiv (Sum.inr pairChordPath.secondLeaf)) = _
    rw [host.disjointSum_rotation_right]
    rfl
  change Equiv.swap ((summed.joinVertexCorners a b).rotation c)
    ((summed.joinVertexCorners a b).rotation d)
    ((summed.joinVertexCorners a b).rotation c) = d
  rw [hd]
  exact Equiv.swap_apply_left _ _

/-- In the pair chord joined map, the first leaf rotates to the old successor of the first dart. -/
theorem pairChordJoinedMap_firstLeaf (host : MapCode)
    (hwell : host.WellFormed)
    (first second : Fin host.dartCount) :
    (host.pairChordJoinedMap first second).rotation
      host.pairChordFirstLeafDart =
        host.pairChordLiftOldDart (host.rotation first) := by
  let summed := host.disjointSum pairChordPath
  let a := host.pairChordLiftOldDart first
  let b := host.pairChordFirstLeafDart
  let c := host.pairChordLiftOldDart second
  let d := host.pairChordSecondLeafDart
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed pairChordPath hwell pairChordPath_isPlanar.1
  have hbc : b ≠ c := by
    intro h
    exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
  have hbd : b ≠ d := by
    intro h
    exact pairChordPath_leaves_distinct
      (Sum.inr.inj (finSumFinEquiv.injective h)).symm
  have hb : summed.rotation b = b := by
    change (host.disjointSum pairChordPath).rotation
      (finSumFinEquiv (Sum.inr pairChordPath.firstLeaf)) = _
    rw [host.disjointSum_rotation_right]
    rfl
  have hfirst : (summed.joinVertexCorners a b).rotation b =
      host.pairChordLiftOldDart (host.rotation first) := by
    change Equiv.swap (summed.rotation a) (summed.rotation b)
      (summed.rotation b) = _
    rw [Equiv.swap_apply_right]
    exact host.disjointSum_rotation_left pairChordPath first
  change ((summed.joinVertexCorners a b).joinVertexCorners c d).rotation b = _
  rw [(summed.joinVertexCorners a b).joinVertexCorners_rotation_eq_of_ne
    (summed.joinVertexCorners_wellFormed hsum a b) c d b hbc hbd]
  exact hfirst

/-- In the pair chord joined map, the second leaf rotates to the old successor of the second dart. -/
theorem pairChordJoinedMap_secondLeaf (host : MapCode)
    (hwell : host.WellFormed)
    (first second : Fin host.dartCount)
    (hdistinct : first ≠ second) :
    (host.pairChordJoinedMap first second).rotation
      host.pairChordSecondLeafDart =
        host.pairChordLiftOldDart (host.rotation second) := by
  let summed := host.disjointSum pairChordPath
  let a := host.pairChordLiftOldDart first
  let b := host.pairChordFirstLeafDart
  let c := host.pairChordLiftOldDart second
  let d := host.pairChordSecondLeafDart
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed pairChordPath hwell pairChordPath_isPlanar.1
  have hca : c ≠ a := by
    intro h
    exact hdistinct (Sum.inl.inj (finSumFinEquiv.injective h)).symm
  have hcb : c ≠ b := by
    intro h
    exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hfirst : (summed.joinVertexCorners a b).rotation c =
      host.pairChordLiftOldDart (host.rotation second) := by
    rw [summed.joinVertexCorners_rotation_eq_of_ne hsum a b c hca hcb]
    exact host.disjointSum_rotation_left pairChordPath second
  change Equiv.swap ((summed.joinVertexCorners a b).rotation c)
    ((summed.joinVertexCorners a b).rotation d)
    ((summed.joinVertexCorners a b).rotation d) = _
  rw [Equiv.swap_apply_right]
  exact hfirst

/-- In the pair chord joined map, other host darts keep their rotation. -/
theorem pairChordJoinedMap_otherOld (host : MapCode)
    (hwell : host.WellFormed)
    (first second dart : Fin host.dartCount)
    (hfirst : dart ≠ first) (hsecond : dart ≠ second) :
    (host.pairChordJoinedMap first second).rotation
      (host.pairChordLiftOldDart dart) =
        host.pairChordLiftOldDart (host.rotation dart) := by
  let summed := host.disjointSum pairChordPath
  let a := host.pairChordLiftOldDart first
  let b := host.pairChordFirstLeafDart
  let c := host.pairChordLiftOldDart second
  let d := host.pairChordSecondLeafDart
  let x := host.pairChordLiftOldDart dart
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed pairChordPath hwell pairChordPath_isPlanar.1
  have hxa : x ≠ a := by
    intro h
    exact hfirst (Sum.inl.inj (finSumFinEquiv.injective h))
  have hxb : x ≠ b := by
    intro h
    exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hxc : x ≠ c := by
    intro h
    exact hsecond (Sum.inl.inj (finSumFinEquiv.injective h))
  have hxd : x ≠ d := by
    intro h
    exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
  change ((summed.joinVertexCorners a b).joinVertexCorners c d).rotation x = _
  rw [(summed.joinVertexCorners a b).joinVertexCorners_rotation_eq_of_ne
    (summed.joinVertexCorners_wellFormed hsum a b) c d x hxc hxd]
  rw [summed.joinVertexCorners_rotation_eq_of_ne hsum a b x hxa hxb]
  exact host.disjointSum_rotation_left pairChordPath dart

/-- In the pair chord joined map, interior path darts keep their path rotation. -/
theorem pairChordJoinedMap_pathInterior (host : MapCode)
    (hwell : host.WellFormed)
    (first second : Fin host.dartCount)
    (dart : Fin pairChordPath.dartCount)
    (hfirst : dart ≠ pairChordPath.firstLeaf)
    (hsecond : dart ≠ pairChordPath.secondLeaf) :
    (host.pairChordJoinedMap first second).rotation
      (host.pairChordLiftPathDart dart) =
        host.pairChordLiftPathDart (pairChordPath.rotation dart) := by
  let summed := host.disjointSum pairChordPath
  let a := host.pairChordLiftOldDart first
  let b := host.pairChordFirstLeafDart
  let c := host.pairChordLiftOldDart second
  let d := host.pairChordSecondLeafDart
  let x := host.pairChordLiftPathDart dart
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed pairChordPath hwell pairChordPath_isPlanar.1
  have hxa : x ≠ a := by
    intro h
    exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
  have hxb : x ≠ b := by
    intro h
    exact hfirst (Sum.inr.inj (finSumFinEquiv.injective h))
  have hxc : x ≠ c := by
    intro h
    exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
  have hxd : x ≠ d := by
    intro h
    exact hsecond (Sum.inr.inj (finSumFinEquiv.injective h))
  change ((summed.joinVertexCorners a b).joinVertexCorners c d).rotation x = _
  rw [(summed.joinVertexCorners a b).joinVertexCorners_rotation_eq_of_ne
    (summed.joinVertexCorners_wellFormed hsum a b) c d x hxc hxd]
  rw [summed.joinVertexCorners_rotation_eq_of_ne hsum a b x hxa hxb]
  exact host.disjointSum_rotation_right pairChordPath dart

end SymPlGH.Source.MapCode
