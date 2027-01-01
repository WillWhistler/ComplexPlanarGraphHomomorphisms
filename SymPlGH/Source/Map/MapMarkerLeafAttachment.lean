module

public import SymPlGH.Source.Map.MapDisjointSumPlanar
public import SymPlGH.Source.Map.MapVertexCornerJoinDifferentComponents

/-!
# Attaching a pendant edge to a plane map

A fresh one-edge component has two singleton rotation vertices.  Joining
one of them to an existing vertex corner attaches a pendant edge while
the other remains a leaf.  The operation preserves componentwise
planarity; leaving the one-edge component separate covers an isolated
variable marker.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- The one-edge plane map with two singleton endpoint vertices. -/
def markerEdgeMap : MapCode where
  dartCount := 2
  rotation := id
  pairing := fun dart => if dart = 0 then 1 else 0

/-- The one-edge marker map is planar. -/
theorem markerEdgeMap_isPlanar : markerEdgeMap.IsPlanar := by
  decide

def markerNearIndex : Fin markerEdgeMap.dartCount :=
  ⟨0, by decide⟩

def markerLeafIndex : Fin markerEdgeMap.dartCount :=
  ⟨1, by decide⟩

/-- Join the first endpoint of a fresh marker edge to the old vertex
corner at `dart`.  The second endpoint is a new pendant leaf. -/
def attachMarkerLeaf (code : MapCode)
    (dart : Fin code.dartCount) : MapCode :=
  (code.disjointSum markerEdgeMap).joinVertexCorners
    (finSumFinEquiv (Sum.inl dart))
    (finSumFinEquiv (Sum.inr markerNearIndex))

/-- The old dart inside the extended map. -/
def markerOldDart (code : MapCode)
    (dart : Fin code.dartCount) :
    Fin (code.attachMarkerLeaf dart).dartCount :=
  finSumFinEquiv (Sum.inl dart)

/-- The new dart joined to the old variable vertex. -/
def markerNearDart (code : MapCode)
    (dart : Fin code.dartCount) :
    Fin (code.attachMarkerLeaf dart).dartCount :=
  finSumFinEquiv (Sum.inr markerNearIndex)

/-- The new singleton leaf dart. -/
def markerLeafDart (code : MapCode)
    (dart : Fin code.dartCount) :
    Fin (code.attachMarkerLeaf dart).dartCount :=
  finSumFinEquiv (Sum.inr markerLeafIndex)

/-- The marker dart follows the selected old dart in the new cyclic
rotation. -/
theorem attachMarkerLeaf_rotation_oldAnchor
    (code : MapCode) (dart : Fin code.dartCount) :
    (code.attachMarkerLeaf dart).rotation
        (code.markerOldDart dart) =
      code.markerNearDart dart := by
  change Equiv.swap
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inl dart)))
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inr markerNearIndex)))
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inl dart))) =
    finSumFinEquiv (Sum.inr markerNearIndex)
  rw [Equiv.swap_apply_left]
  exact code.disjointSum_rotation_right markerEdgeMap markerNearIndex

/-- The selected old successor follows the marker dart. -/
theorem attachMarkerLeaf_rotation_near
    (code : MapCode) (dart : Fin code.dartCount) :
    (code.attachMarkerLeaf dart).rotation
        (code.markerNearDart dart) =
      finSumFinEquiv (Sum.inl (code.rotation dart)) := by
  change Equiv.swap
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inl dart)))
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inr markerNearIndex)))
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inr markerNearIndex))) = _
  rw [Equiv.swap_apply_right]
  exact code.disjointSum_rotation_left markerEdgeMap dart

/-- The second endpoint of the added edge remains a singleton leaf
vertex. -/
theorem attachMarkerLeaf_rotation_leaf
    (code : MapCode) (dart : Fin code.dartCount) :
    (code.attachMarkerLeaf dart).rotation
        (code.markerLeafDart dart) =
      code.markerLeafDart dart := by
  have hfirst :
      (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inr markerLeafIndex)) ≠
        (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inl dart)) := by
    rw [code.disjointSum_rotation_right markerEdgeMap,
      code.disjointSum_rotation_left markerEdgeMap]
    intro h
    have htag := finSumFinEquiv.injective h
    cases htag
  have hsecond :
      (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inr markerLeafIndex)) ≠
        (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inr markerNearIndex)) := by
    rw [code.disjointSum_rotation_right markerEdgeMap,
      code.disjointSum_rotation_right markerEdgeMap]
    intro h
    have hindex : markerLeafIndex = markerNearIndex :=
      Sum.inr.inj (finSumFinEquiv.injective h)
    exact (by decide : markerLeafIndex ≠ markerNearIndex) hindex
  change Equiv.swap _ _
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inr markerLeafIndex))) = _
  rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
  exact code.disjointSum_rotation_right markerEdgeMap markerLeafIndex

/-- The cyclic successor of an unselected old dart is unchanged. -/
theorem attachMarkerLeaf_rotation_oldOther
    (code : MapCode) (hwell : code.WellFormed)
    (selected other : Fin code.dartCount)
    (hother : other ≠ selected) :
    (code.attachMarkerLeaf selected).rotation
        (code.markerOldDart other) =
      finSumFinEquiv (Sum.inl (code.rotation other)) := by
  have hfirst :
      (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inl other)) ≠
        (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inl selected)) := by
    rw [code.disjointSum_rotation_left markerEdgeMap,
      code.disjointSum_rotation_left markerEdgeMap]
    exact fun h => hother
      (hwell.1.1 (Sum.inl.inj (finSumFinEquiv.injective h)))
  have hsecond :
      (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inl other)) ≠
        (code.disjointSum markerEdgeMap).rotation
          (finSumFinEquiv (Sum.inr markerNearIndex)) := by
    rw [code.disjointSum_rotation_left markerEdgeMap,
      code.disjointSum_rotation_right markerEdgeMap]
    intro h
    have htag := finSumFinEquiv.injective h
    cases htag
  change Equiv.swap _ _
      ((code.disjointSum markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inl other))) = _
  rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
  exact code.disjointSum_rotation_left markerEdgeMap other

/-- The two new darts remain paired as one graph edge. -/
theorem attachMarkerLeaf_pairing_near
    (code : MapCode) (dart : Fin code.dartCount) :
    (code.attachMarkerLeaf dart).pairing
        (code.markerNearDart dart) =
      code.markerLeafDart dart := by
  change (code.disjointSum markerEdgeMap).pairing
      (finSumFinEquiv (Sum.inr markerNearIndex)) = _
  rw [code.disjointSum_pairing_right markerEdgeMap]
  rfl

/-- The marker leaf dart is paired with the near dart. -/
theorem attachMarkerLeaf_pairing_leaf
    (code : MapCode) (dart : Fin code.dartCount) :
    (code.attachMarkerLeaf dart).pairing
        (code.markerLeafDart dart) =
      code.markerNearDart dart := by
  change (code.disjointSum markerEdgeMap).pairing
      (finSumFinEquiv (Sum.inr markerLeafIndex)) = _
  rw [code.disjointSum_pairing_right markerEdgeMap]
  rfl

/-- Attaching one marker leaf at any old dart preserves componentwise
planarity, even when the old map has several components. -/
theorem attachMarkerLeaf_isPlanar
    (code : MapCode) (hplane : code.IsPlanar)
    (dart : Fin code.dartCount) :
    (code.attachMarkerLeaf dart).IsPlanar := by
  let summed := code.disjointSum markerEdgeMap
  let hsum : summed.IsPlanar :=
    code.disjointSum_isPlanar markerEdgeMap hplane
      markerEdgeMap_isPlanar
  have hseparate :
      ¬ (summed.componentPermutationSystem hsum.1).Connected
          (summed.rotation (finSumFinEquiv (Sum.inl dart)))
          (summed.rotation
            (finSumFinEquiv (Sum.inr markerNearIndex))) := by
    rw [code.disjointSum_rotation_left markerEdgeMap dart,
      code.disjointSum_rotation_right markerEdgeMap markerNearIndex]
    exact code.disjointSum_not_connected_left_right
      markerEdgeMap hplane.1 markerEdgeMap_isPlanar.1
      (code.rotation dart)
      (markerEdgeMap.rotation
        (show Fin markerEdgeMap.dartCount from markerNearIndex))
  exact summed.joinVertexCorners_isPlanar_of_not_connected
    hsum (finSumFinEquiv (Sum.inl dart))
    (finSumFinEquiv (Sum.inr markerNearIndex)) hseparate

/-- An isolated variable marker is a separate one-edge plane component. -/
theorem disjointMarkerEdge_isPlanar
    (code : MapCode) (hplane : code.IsPlanar) :
    (code.disjointSum markerEdgeMap).IsPlanar :=
  code.disjointSum_isPlanar markerEdgeMap hplane
    markerEdgeMap_isPlanar

/-- One marker step either attaches a pendant edge at an existing
vertex corner or adds an isolated variable's marker component. -/
inductive MarkerLeafStep : MapCode → MapCode → Prop
  | attached (code : MapCode) (dart : Fin code.dartCount) :
      MarkerLeafStep code (code.attachMarkerLeaf dart)
  | isolated (code : MapCode) :
      MarkerLeafStep code (code.disjointSum markerEdgeMap)

/-- A marker leaf step keeps a map planar. -/
theorem MarkerLeafStep.isPlanar
    {before after : MapCode}
    (step : MarkerLeafStep before after)
    (hplane : before.IsPlanar) : after.IsPlanar := by
  cases step with
  | attached dart => exact before.attachMarkerLeaf_isPlanar hplane dart
  | isolated => exact before.disjointMarkerEdge_isPlanar hplane

/-- Every marker step adds exactly two darts, one new graph edge. -/
theorem MarkerLeafStep.dartCount
    {before after : MapCode}
    (step : MarkerLeafStep before after) :
    after.dartCount = before.dartCount + 2 := by
  cases step with
  | attached dart => rfl
  | isolated => rfl

/-- A trace with an exact number of marker leaves. -/
inductive MarkerLeafSteps : ℕ → MapCode → MapCode → Prop
  | zero (code : MapCode) : MarkerLeafSteps 0 code code
  | succ {count : ℕ} {before middle after : MapCode}
      (prior : MarkerLeafSteps count before middle)
      (step : MarkerLeafStep middle after) :
      MarkerLeafSteps (count + 1) before after

/-- A sequence of marker leaf steps keeps a map planar. -/
theorem MarkerLeafSteps.isPlanar
    {count : ℕ} {before after : MapCode}
    (steps : MarkerLeafSteps count before after)
    (hplane : before.IsPlanar) : after.IsPlanar := by
  induction steps with
  | zero code => exact hplane
  | succ prior step ih => exact step.isPlanar (ih hplane)

/-- Each marker leaf step adds two darts. -/
theorem MarkerLeafSteps.dartCount
    {count : ℕ} {before after : MapCode}
    (steps : MarkerLeafSteps count before after) :
    after.dartCount = before.dartCount + 2 * count := by
  induction steps with
  | zero code => simp
  | succ prior step ih =>
      rw [step.dartCount, ih]
      omega

/-- At marker step `index`, select an old dart for the variable vertex,
or select `none` for an isolated marker component. -/
abbrev MarkerLeafSchedule :=
  (index : ℕ) → (code : MapCode) → Option (Fin code.dartCount)

/-- Reconstruct a map by performing exactly `count` scheduled marker
insertions.  The schedule may depend on the map built by earlier steps. -/
def MarkerLeafSchedule.build (schedule : MarkerLeafSchedule)
    (count : ℕ) (base : MapCode) : MapCode :=
  match count with
  | 0 => base
  | index + 1 =>
      let previous := schedule.build index base
      match schedule index previous with
      | none => previous.disjointSum markerEdgeMap
      | some dart => previous.attachMarkerLeaf dart

/-- The recursive constructor carries the complete counted surgery
certificate, including the isolated-variable steps. -/
theorem MarkerLeafSchedule.build_steps (schedule : MarkerLeafSchedule)
    (count : ℕ) (base : MapCode) :
    MarkerLeafSteps count base (schedule.build count base) := by
  induction count with
  | zero => exact .zero base
  | succ index ih =>
      simp only [MarkerLeafSchedule.build]
      cases schedule index (schedule.build index base) with
      | none => exact .succ ih (.isolated _)
      | some dart => exact .succ ih (.attached _ dart)

/-- Building a marker leaf schedule on a planar map gives a planar map. -/
theorem MarkerLeafSchedule.build_isPlanar
    (schedule : MarkerLeafSchedule) (count : ℕ)
    (base : MapCode) (hplane : base.IsPlanar) :
    (schedule.build count base).IsPlanar :=
  (schedule.build_steps count base).isPlanar hplane

/-- Building a marker leaf schedule adds two darts per leaf. -/
theorem MarkerLeafSchedule.build_dartCount
    (schedule : MarkerLeafSchedule) (count : ℕ)
    (base : MapCode) :
    (schedule.build count base).dartCount =
      base.dartCount + 2 * count :=
  (schedule.build_steps count base).dartCount

end SymPlGH.Source.MapCode
