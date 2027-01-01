module

public import SymPlGH.Problem.Swept.SweptPointAvoidance
public import SymPlGH.Problem.Swept.SweptProperArcPhysicalGate
public import SymPlGH.Problem.RoundDiskChord
public import SymPlGH.Problem.MatchedSweepOldGerms

/-!
# Access to an actual swept gate without touching the marked vacua

A short inward arc at the gate avoids the finite marked set.
A simple path through the punctured cell joins the owner to this arc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- There is a simple path from the cell to a rim point avoiding a closed excluded set. -/
theorem exists_simplePath_from_sweptCell_toRim_avoidingClosed (C : Plane ≃ₜ Plane)
    {excluded : Set Plane} (closed : IsClosed excluded)
    (connected : IsPreconnected (interior (homeomorphicClosedDisk C) \ excluded))
    {x z : Plane} (start : x ∈ interior (homeomorphicClosedDisk C) \ excluded)
    (gate : z ∈ frontier (homeomorphicClosedDisk C)) (away : z ∉ excluded) :
    ∃ path : Path x z, Function.Injective path ∧
      ∀ t : I, t ≠ 1 → path t ∈ interior (homeomorphicClosedDisk C) \ excluded := by
  let U := interior (homeomorphicClosedDisk C)
  have distinct : x ≠ z := fun same => gate.2 (same ▸ start.1)
  have sealed : IsClosed (homeomorphicClosedDisk C) := (homeomorphicClosedDisk_isCompact C).isClosed
  let inward := (roundDiskChord C x z).symm
  have inside (t : I) (live : t ≠ 0) : inward t ∈ U := by
    change roundDiskChord C x z (unitInterval.symm t) ∈ interior (homeomorphicClosedDisk C)
    refine roundDiskChord_inside_of_start C start.1 (sealed.closure_eq ▸ gate.1) _ ?_
    exact fun h => live (symm_involutive.injective (h.trans (symm_zero).symm))
  let openTimes := inward ⁻¹' excludedᶜ
  have openT : IsOpen openTimes := closed.isOpen_compl.preimage inward.continuous
  have zeroIn : (0 : I) ∈ openTimes := by
    change inward 0 ∉ excluded
    rwa [inward.source]
  obtain ⟨ε,pos,small,includes⟩ := exists_smallIntervalPrefix openT zeroIn
  let u : I := ⟨ε,⟨pos.le,small⟩⟩
  have uPos : (0 : I) < u := pos
  let arm : Path z (inward u) := {
    toContinuousMap := inward.toContinuousMap.comp (middleParameter 0 u uPos.le)
    source' := by
      change inward (middleParameter 0 u uPos.le 0) = z
      rw [middleParameter_zero,inward.source]
    target' := by
      change inward (middleParameter 0 u uPos.le 1) = inward u
      rw [middleParameter_one] }
  have straight : Function.Injective inward :=
    (roundDiskChord_simple C distinct).comp symm_involutive.injective
  have armSimple : Function.Injective arm :=
    straight.comp (middleParameter_strictMono 0 u uPos).injective
  have armInside (t : I) (live : t ≠ 0) : arm t ∈ U \ excluded := by
    let s := middleParameter 0 u uPos.le t
    have gt : (0 : I) < s := by
      rw [← middleParameter_zero (0 : I) u uPos.le]
      exact (middleParameter_strictMono 0 u uPos) (lt_of_le_of_ne bot_le live.symm)
    have below : (s : ℝ) ≤ ε := (middleParameter_bounds 0 u uPos.le t).2
    exact ⟨inside s gt.ne',includes s below⟩
  have atEnd : inward u ∈ U \ excluded := arm.target ▸ armInside 1 one_ne_zero
  have armRange : range arm.symm ⊆ Insert.insert z (U \ excluded) := by
    rw [Path.symm_range]
    rintro _ ⟨t,rfl⟩
    by_cases first : t = 0
    · exact Or.inl (first ▸ arm.source)
    · exact Or.inr (armInside t first)
  have join : ∃ path : Path x z, Function.Injective path ∧ range path ⊆ Insert.insert z (U \ excluded) := by
    by_cases same : x = inward u
    · exact ⟨arm.symm.cast same rfl,armSimple.comp symm_involutive.injective,armRange⟩
    obtain ⟨body,_,bodySimple,bodyRange⟩ := Polygonal.exists_injective_polygonal_arc
      (isOpen_interior.sdiff closed) connected start atEnd same
    obtain ⟨path,simple,stays⟩ := exists_simplePath_of_joinedArcs body.strictPath arm.symm bodySimple
      (armSimple.comp symm_involutive.injective) distinct
    exact ⟨path,simple,stays.trans (union_subset (bodyRange.trans (subset_insert z _)) armRange)⟩
  obtain ⟨path,simple,stays⟩ := join
  refine ⟨path,simple,fun t before => ?_⟩
  exact (stays (mem_range_self t)).resolve_left (fun endAt =>
    before (simple (endAt.trans path.target.symm)))

/-- There is a simple path from the cell to a rim point avoiding the given points. -/
theorem exists_simplePath_from_sweptCell_toRim (C : Plane ≃ₜ Plane)
    {points : Set Plane} (finite : points.Finite) {x z : Plane}
    (start : x ∈ interior (homeomorphicClosedDisk C) \ points)
    (gate : z ∈ frontier (homeomorphicClosedDisk C)) (away : z ∉ points) :
    ∃ path : Path x z, Function.Injective path ∧
      ∀ t : I, t ≠ 1 → path t ∈ interior (homeomorphicClosedDisk C) \ points := by
  have preconnected : IsPreconnected (interior (homeomorphicClosedDisk C)) := by
    rw [homeomorphicClosedDisk_interior_eq]
    exact (convex_ball _ _).isPreconnected.image _ C.continuous.continuousOn
  exact exists_simplePath_from_sweptCell_toRim_avoidingClosed C finite.isClosed
    (IsPreconnected.diff_finite_planePoints preconnected isOpen_interior finite) start gate away

/-- Every interior point of the cell off a finite set has a simple path to the physical gate point
    that stays in the interior off the set until its end. -/
theorem SweptPhysicalGate.exists_path_avoiding {H C : Plane ≃ₜ Plane} {physical points : Set Plane}
    (gate : SweptPhysicalGate H C physical) (finite : points.Finite)
    (insidePoints : points ⊆ interior (homeomorphicClosedDisk C)) {x : Plane}
    (start : x ∈ interior (homeomorphicClosedDisk C) \ points) :
    ∃ path : Path x gate.point, Function.Injective path ∧
      (∀ t : I, t ≠ 1 → path t ∈ interior (homeomorphicClosedDisk C) \ points) ∧
      gate.point ∈ physical := by
  have away : gate.point ∉ points := fun inPoints => gate.on_cell.2 (insidePoints inPoints)
  obtain ⟨path,simple,interiorPath⟩ := exists_simplePath_from_sweptCell_toRim C finite start gate.on_cell away
  exact ⟨path,simple,interiorPath,gate.physicalRim ⟨gate.onRim,gate.near⟩⟩

end PlanarHom.MultiGraph
