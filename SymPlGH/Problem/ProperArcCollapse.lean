module

public import SymPlGH.Problem.SimpleArcAmbientAxis
public import PlanarHom.PlanarProperLocalizedCollapse
public import PlanarHom.ProperPlaneCollapse

/-!
# Proper collapse of a simple plane arc with a fixed exterior
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval
open scoped Convex

set_option maxRecDepth 1800 in
/-- Conjugating the axial collapse by a simple arc's ambient chart
collapses exactly its range to its source. Every point of the
chosen disjoint compact set is fixed. -/
theorem exists_properArcCollapse {p q : Plane} (arc : Path p q) (simple : Function.Injective arc)
    {kept : Set Plane} (compact : IsCompact kept) (apart : Disjoint kept (range arc)) :
    ∃ collapse : ProperPlaneCollapse (range arc) p, ∀ x ∈ kept, collapse.map x = x := by
  obtain ⟨H,coordinates⟩ := exists_parametrizedSimpleArcChart arc simple
  let endpoint : Plane := (1,0)
  let axis := segment ℝ endpoint (0 : Plane)
  have nonzero : endpoint ≠ 0 := by
    intro h
    have fst := congrArg Prod.fst h
    norm_num [endpoint] at fst
  have segmentRead (t : I) : Path.segment (0 : Plane) endpoint t = ((t : ℝ),0) := by
    change AffineMap.lineMap (0 : Plane) endpoint (t : ℝ) = _
    simp [AffineMap.lineMap_apply_module,endpoint]
  have image : H '' axis = range arc := by
    have axisRead : axis = range (Path.segment (0 : Plane) endpoint) := by
      rw [Path.range_segment]
      exact segment_symm ℝ _ _
    rw [axisRead,← range_comp]
    congr 1
    funext t
    exact (congrArg H (segmentRead t)).trans (coordinates t)
  have centre : H (0 : Plane) = p := (coordinates 0).trans arc.source
  have axisRead (x : Plane) : H.symm x ∈ axis ↔ x ∈ range arc := by
    rw [← image]
    constructor
    · intro h
      exact ⟨H.symm x,h,H.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      rwa [H.symm_apply_apply]
  let old := H.symm '' kept
  have oldCompact : IsCompact old := compact.image H.symm.continuous
  have oldApart : Disjoint old axis := by
    apply disjoint_left.mpr
    rintro _ ⟨x,seen,rfl⟩ hit
    exact disjoint_left.mp apart seen ((axisRead x).mp hit)
  obtain ⟨seg,proper,onto,_,_⟩ :=
    SegmentCollapse.exists_properLocalizedSegmentCollapse endpoint 0 nonzero oldCompact oldApart
  let map : C(Plane,Plane) := ⟨fun x => H (seg.map (H.symm x)),
    H.continuous.comp (seg.map.continuous.comp H.symm.continuous)⟩
  have atCentre : H.symm p = (0 : Plane) := H.symm_apply_eq.mpr centre.symm
  let collapse : ProperPlaneCollapse (range arc) p := {
    map := map
    proper := H.isProperMap.comp (proper.comp H.symm.isProperMap)
    onto := H.surjective.comp (onto.comp H.symm.surjective)
    fibers := by
      intro x y
      change H (seg.map (H.symm x)) = H (seg.map (H.symm y)) ↔ _
      rw [H.injective.eq_iff,seg.fibers,H.symm.injective.eq_iff,axisRead,axisRead]
    center_mem := arc.source_mem_range
    center_fixed := by
      change H (seg.map (H.symm p)) = p
      rw [atCentre,seg.target,centre] }
  refine ⟨collapse,?_⟩
  intro x shown
  change H (seg.map (H.symm x)) = x
  rw [seg.fixed _ ⟨x,shown,rfl⟩,H.apply_symm_apply]

namespace ProperPlaneCollapse

variable {S T : Set Plane} {c : Plane}

end ProperPlaneCollapse
end PlanarHom.MultiGraph
