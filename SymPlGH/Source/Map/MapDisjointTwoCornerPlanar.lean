module

public import SymPlGH.Source.Map.MapDisjointSumJoinFace
public import SymPlGH.Source.Map.MapDisjointSumJoinVertexSeparation
public import SymPlGH.Source.Map.MapDisjointSumPlanar
public import SymPlGH.Source.Map.MapJoinRotationFixed
/-!
# Two planar corner joins without fixed-leaf hypotheses

The first join attaches a separate two-port component.  The second
join is planar when the two remaining corners lie on the faces joined
by the first.  The host corners may belong to nontrivial vertex
rotations; this is needed when inserting a binary constraint between
two variable vertices of a planar incidence map.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- A two-port component can attach at two arbitrary host corners on
one face.  Its chosen ports must be on one face and distinct vertices.
The conclusion concerns the map after both vertex identifications. -/
theorem disjointSum_twoCornerJoins_isPlanar
    (left right : MapCode)
    (hleft : left.IsPlanar) (hright : right.IsPlanar)
    (leftFirst leftSecond : Fin left.dartCount)
    (rightFirst rightSecond : Fin right.dartCount)
    (hleftDistinct : leftSecond ≠ leftFirst)
    (hrightDistinct : rightSecond ≠ rightFirst)
    (hleftFace : (left.facePermutation hleft.1).SameCycle
      (left.rotation leftSecond) (left.rotation leftFirst))
    (hrightFace : (right.facePermutation hright.1).SameCycle
      (right.rotation rightSecond) (right.rotation rightFirst))
    (hrightVertexSeparate :
      ¬(right.rotationPermutation hright.1).SameCycle
        rightSecond (right.rotation rightFirst)) :
    (((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl leftFirst))
      (finSumFinEquiv (Sum.inr rightFirst))).joinVertexCorners
        (finSumFinEquiv (Sum.inl leftSecond))
        (finSumFinEquiv (Sum.inr rightSecond))).IsPlanar := by
  let summed := left.disjointSum right
  let first : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl leftFirst)
  let second : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr rightFirst)
  let laterLeft : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl leftSecond)
  let laterRight : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr rightSecond)
  let joined := summed.joinVertexCorners first second
  have hsum : summed.IsPlanar :=
    left.disjointSum_isPlanar right hleft hright
  have hnotConnected :
      ¬(summed.componentPermutationSystem hsum.1).Connected
        (summed.rotation first) (summed.rotation second) := by
    rw [left.disjointSum_rotation_left right leftFirst,
      left.disjointSum_rotation_right right rightFirst]
    exact left.disjointSum_not_connected_left_right right
      hleft.1 hright.1 _ _
  have hjoined : joined.IsPlanar :=
    summed.joinVertexCorners_isPlanar_of_not_connected
      hsum first second hnotConnected
  have hface : (joined.facePermutation hjoined.1).SameCycle
      (finSumFinEquiv (Sum.inl (left.rotation leftSecond)))
      (finSumFinEquiv (Sum.inr (right.rotation rightSecond))) :=
    left.disjointSum_join_sameFace_of_oldFaces right
      hleft.1 hright.1 leftFirst (left.rotation leftSecond)
      rightFirst (right.rotation rightSecond)
      hleftFace hrightFace
  have hvertex :
      ¬(joined.rotationPermutation hjoined.1).SameCycle
        laterLeft laterRight :=
    left.disjointSum_join_not_sameVertex_left_right right
      hleft.1 hright.1 leftFirst leftSecond
      rightFirst rightSecond hrightVertexSeparate
  have hleftNe : laterLeft ≠ first := by
    intro heq
    exact hleftDistinct
      (Sum.inl.inj (finSumFinEquiv.injective heq))
  have hrightNe : laterRight ≠ second := by
    intro heq
    exact hrightDistinct
      (Sum.inr.inj (finSumFinEquiv.injective heq))
  have hleftCross : laterLeft ≠ second := by
    intro heq
    exact Sum.inl_ne_inr (finSumFinEquiv.injective heq)
  have hrightCross : laterRight ≠ first := by
    intro heq
    exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
  have hleftRotation : joined.rotation laterLeft =
      finSumFinEquiv (Sum.inl (left.rotation leftSecond)) := by
    rw [summed.joinVertexCorners_rotation_eq_of_ne hsum.1
      first second laterLeft hleftNe hleftCross]
    exact left.disjointSum_rotation_left right leftSecond
  have hrightRotation : joined.rotation laterRight =
      finSumFinEquiv (Sum.inr (right.rotation rightSecond)) := by
    rw [summed.joinVertexCorners_rotation_eq_of_ne hsum.1
      first second laterRight hrightCross hrightNe]
    exact left.disjointSum_rotation_right right rightSecond
  exact joined.joinVertexCorners_isPlanar_of_sameFace hjoined
    laterLeft laterRight hvertex
    (by simpa only [hleftRotation, hrightRotation] using hface)

end SymPlGH.Source.MapCode
