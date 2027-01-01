module

public import SymPlGH.Problem.Swept.SweptGateAccess
public import SymPlGH.Problem.ClosedDiskCollarArcs

/-!
# Cross the original window of a swept cell

The interior approach stays in the selected cell and avoids its
marked points. The exterior leg remains in the gate window.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- A short radial leg crosses from a literal rim point into the
exterior and stays in any specified open window about that point. -/
theorem exists_exteriorGateLeg (H : Plane ≃ₜ Plane) {z : Plane} {window : Set Plane}
    (onRim : z ∈ frontier (homeomorphicClosedDisk H))
    (openWindow : IsOpen window) (near : z ∈ window) :
    ∃ (outside : Plane) (leg : Path z outside), Function.Injective leg ∧ range leg ⊆ window ∧
      ∀ t : I, t ≠ 0 → leg t ∉ homeomorphicClosedDisk H := by
  let arm := homeomorphicDiskCollarArc H 2 z
  have openTimes : IsOpen (arm ⁻¹' window) := openWindow.preimage arm.continuous
  have zeroNear : (0 : I) ∈ arm ⁻¹' window := by
    change arm 0 ∈ window
    simpa only [arm, homeomorphicDiskCollarArc_zero] using near
  obtain ⟨ε,positive,small,within⟩ := exists_smallIntervalPrefix openTimes zeroNear
  let cut : I := ⟨ε,positive.le,small⟩
  have cutPositive : (0 : I) < cut := positive
  let leg : Path z (arm cut) := {
    toContinuousMap := arm.comp (middleParameter 0 cut cutPositive.le)
    source' := by
      change arm (middleParameter 0 cut cutPositive.le 0) = z
      rw [middleParameter_zero, show arm 0 = z from homeomorphicDiskCollarArc_zero H z]
    target' := by
      change arm (middleParameter 0 cut cutPositive.le 1) = arm cut
      rw [middleParameter_one] }
  have shell : z ∈ H '' Metric.sphere (0 : Plane) 1 := (homeomorphicClosedDisk_frontier_eq H) ▸ onRim
  have large : (1 : ℝ) < 2 := by norm_num
  refine ⟨arm cut,leg,?_,?_,?_⟩
  · intro s t equal
    apply (middleParameter_strictMono 0 cut cutPositive).injective
    exact (homeomorphicDiskCollarArc_injective H large shell shell equal).2
  · rintro _ ⟨t,rfl⟩
    exact within _ (middleParameter_bounds 0 cut cutPositive.le t).2
  · intro t later
    apply homeomorphicDiskCollarArc_off_inner H large shell
    rw [show (0 : ℝ) = (middleParameter 0 cut cutPositive.le 0 : ℝ) from
      congrArg Subtype.val (middleParameter_zero 0 cut cutPositive.le).symm]
    exact (middleParameter_strictMono 0 cut cutPositive) (lt_of_le_of_ne bot_le later.symm)

/-- The two legs of the marked exit carry the original gate point. -/
structure SweptGateCrossing {H C : Plane ≃ₜ Plane} {physical : Set Plane}
    (gate : SweptPhysicalGate H C physical) (points : Set Plane) (x : Plane) where
  outside : Plane
  approach : Path x gate.point
  departure : Path gate.point outside
  simple : Function.Injective (approach.trans departure)
  approachInside : ∀ t : I, t ≠ 1 → approach t ∈ interior (homeomorphicClosedDisk C)
  departureOutside : ∀ t : I, t ≠ 0 → departure t ∉ homeomorphicClosedDisk H
  departureNear : range departure ⊆ gate.window
  markedAway : Disjoint (range (approach.trans departure)) points
  onlyRim : range (approach.trans departure) ∩ frontier (homeomorphicClosedDisk H) = {gate.point}
  originalPoint : gate.point ∈ physical

/-- Extend a prescribed oriented approach through the same original
gate. This retains its exact path and therefore all its old contacts. -/
theorem SweptPhysicalGate.crossing_of_approach {H C : Plane ≃ₜ Plane} {physical points : Set Plane}
    (gate : SweptPhysicalGate H C physical)
    (contained : interior (homeomorphicClosedDisk C) ⊆ interior (homeomorphicClosedDisk H))
    (insidePoints : points ⊆ interior (homeomorphicClosedDisk C))
    {x : Plane} (approach : Path x gate.point) (approachSimple : Function.Injective approach)
    (inside : ∀ t : I, t ≠ 1 → approach t ∈ interior (homeomorphicClosedDisk C) \ points) :
    ∃ crossing : SweptGateCrossing gate points x, crossing.approach = approach := by
  have atGate : gate.point ∈ physical := gate.physicalRim ⟨gate.onRim,gate.near⟩
  obtain ⟨outside,departure,departureSimple,near,off⟩ :=
    exists_exteriorGateLeg H gate.onRim gate.openWindow gate.near
  have insideOrGate {z : Plane} (on : z ∈ range approach) :
      z = gate.point ∨ z ∈ interior (homeomorphicClosedDisk H) \ points := by
    obtain ⟨t,rfl⟩ := on
    by_cases last : t = 1
    · exact Or.inl (last ▸ approach.target)
    · exact Or.inr ⟨contained (inside t last).1,(inside t last).2⟩
  have outsideOrGate {z : Plane} (on : z ∈ range departure) :
      z = gate.point ∨ z ∉ homeomorphicClosedDisk H := by
    obtain ⟨t,rfl⟩ := on
    by_cases first : t = 0
    · exact Or.inl (first ▸ departure.source)
    · exact Or.inr (off t first)
  have simple := Polygonal.path_trans_injective approach departure approachSimple departureSimple
    (fun _ left right => (insideOrGate left).resolve_right (fun entered =>
      (outsideOrGate right).elim (fun atPoint => gate.onRim.2 (atPoint ▸ entered.1))
        (fun leftDisk => leftDisk (interior_subset entered.1))))
  refine ⟨⟨outside,approach,departure,simple,fun t h => (inside t h).1,off,near,?_,?_,atGate⟩,rfl⟩
  · rw [Path.trans_range]
    apply disjoint_left.mpr
    intro z on atPoint
    have inDisk := interior_subset (contained (insidePoints atPoint))
    have gateOff : z ≠ gate.point := fun h => gate.onRim.2 (h ▸ contained (insidePoints atPoint))
    rcases on with first | second
    · exact ((insideOrGate first).resolve_left gateOff).2 atPoint
    · exact (outsideOrGate second).resolve_left gateOff inDisk
  · rw [Path.trans_range]
    ext z
    constructor
    · rintro ⟨first | second,rim⟩
      · exact (insideOrGate first).resolve_right (fun on => rim.2 on.1)
      · exact (outsideOrGate second).resolve_right (fun on =>
          on ((homeomorphicClosedDisk_isCompact H).isClosed.closure_eq ▸ rim.1))
    · rintro rfl
      exact ⟨Or.inl approach.target_mem_range,gate.onRim⟩

/-- The approach and departure meet exactly at the gate on the
original physical arc. The path avoids both exposed vacuum positions
when they lie in the interior of the swept cell. -/
theorem SweptPhysicalGate.exists_crossing {H C : Plane ≃ₜ Plane} {physical points : Set Plane}
    (gate : SweptPhysicalGate H C physical)
    (contained : interior (homeomorphicClosedDisk C) ⊆ interior (homeomorphicClosedDisk H))
    (finite : points.Finite) (insidePoints : points ⊆ interior (homeomorphicClosedDisk C))
    {x : Plane} (start : x ∈ interior (homeomorphicClosedDisk C) \ points) :
    Nonempty (SweptGateCrossing gate points x) := by
  obtain ⟨approach,simple,inside,_⟩ := gate.exists_path_avoiding finite insidePoints start
  obtain ⟨crossing,_⟩ := gate.crossing_of_approach contained insidePoints approach simple inside
  exact ⟨crossing⟩

end PlanarHom.MultiGraph
