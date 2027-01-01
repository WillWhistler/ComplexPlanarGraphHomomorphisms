module

public import SymPlGH.Problem.BoundaryWindingReplacement
public import SymPlGH.Problem.Body.BodyRimSplice
public import SymPlGH.Problem.RedexDiskSeamArc

/-!
# The exposed body after a graft follows the old contour direction

The literal three-piece read of the sewn boundary preserves winding
at the old interior probe. The changed middle piece lies within the
new branch disk, which misses the old probe.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private def intervalClock (a b : I) : Path a b :=
  ⟨⟨Icc.convexComb a b,by fun_prop⟩,by simp,by simp⟩

private alias halfClock_cover := PlanarHom.MultiGraph.PlaneDrawing.exists_halfParameter

namespace BasedRimWord

variable {A : Type*} {point : A → Plane} {common : Set Plane} {base : Plane}
variable {before after : List A} {H K L : Plane ≃ₜ Plane}

theorem off_interior (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before)
    {z : Plane} (atZ : z ∈ interior (homeomorphicClosedDisk H)) : z ∉ range W.path :=
  fun hit => (W.boundary ▸ hit : z ∈ frontier (homeomorphicClosedDisk H)).2 atZ

/-- Both measured contours, before and after replacing the cap,
have the same winding at any probe in the old body interior. -/
theorem graft_winding
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before)
    (N : BasedRimWord point common (frontier (homeomorphicClosedDisk L)) base after)
    {u v : I} (uv : u ≤ v) (branch : Path (W.path u) (W.path v))
    (meet : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = W.path '' Icc u v)
    (thin : interior (W.path '' Icc u v) = ∅)
    (insideBranch : range branch ⊆ homeomorphicClosedDisk K)
    (oldInside : homeomorphicClosedDisk H ⊆ homeomorphicClosedDisk L)
    (prefixRead : ∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter false t)) =
      W.path.subpath 0 u t)
    (middle : ∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter true t)) = branch t)
    (suffix : ∀ t : I, N.path (PlaneDrawing.halfParameter true t) = W.path.subpath v 1 t)
    {z : Plane} (atZ : z ∈ interior (homeomorphicClosedDisk H)) :
    windingOfLoop N.path z (N.off_interior (interior_mono oldInside atZ)) =
      windingOfLoop W.path z (W.off_interior atZ) := by
  let p : Path base (W.path u) := (W.path.subpath 0 u).cast W.path.source.symm rfl
  let s : Path (W.path u) (W.path v) := W.path.subpath u v
  let q : Path (W.path v) base := (W.path.subpath v 1).cast rfl W.path.target.symm
  let old := (p.trans s).trans q
  let new := (p.trans branch).trans q
  let clock := ((intervalClock 0 u).trans (intervalClock u v)).trans (intervalClock v 1)
  have readOld (t : I) : W.path (clock t) = old t := by
    simp only [clock,old,Path.trans_apply]
    split
    · split <;> rfl
    · rfl
  have oldOff : z ∉ range old := fun ⟨t,hit⟩ => W.off_interior atZ ⟨clock t,(readOld t).trans hit⟩
  have readNew : N.path = new := by
    apply Path.ext
    funext t
    obtain ⟨b,x,rfl⟩ := halfClock_cover t
    cases b
    · rw [Polygonal.trans_left_half]
      obtain ⟨c,y,rfl⟩ := halfClock_cover x
      cases c
      · rw [Polygonal.trans_left_half]
        exact prefixRead y
      · rw [Polygonal.trans_right_half]
        exact middle y
    · rw [Polygonal.trans_right_half]
      exact suffix x
  have newOff : z ∉ range new := readNew ▸ N.off_interior (interior_mono oldInside atZ)
  have readable : windingOfLoop W.path z (W.off_interior atZ) = windingOfLoop old z oldOff :=
    boundaryPathWinding_eq_of_reparam W.path.toContinuousMap old.toContinuousMap
      (W.path.target.trans W.path.source.symm) (old.target.trans old.source.symm) z
      (W.off_interior atZ) oldOff clock.toContinuousMap clock.source clock.target readOld
  have seamInside (t : I) : s t ∈ homeomorphicClosedDisk K := by
    have onSeam : s t ∈ W.path '' Icc u v := (W.path.range_subpath_of_le u v uv).subset (mem_range_self t)
    have pair : s t ∈ homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K := meet.symm ▸ onSeam
    exact pair.2
  have zOff : z ∉ homeomorphicClosedDisk K := by
    intro atK
    have onSeam : z ∈ W.path '' Icc u v := meet ▸ (show z ∈ homeomorphicClosedDisk H ∩
      homeomorphicClosedDisk K from ⟨interior_subset atZ,atK⟩)
    exact (thinDiskIntersection_subset_frontiers H K meet thin onSeam).1.2 atZ
  have leftOff (t : I) : p t ≠ z := fun h => oldOff ((Path.trans_range _ _).superset (Or.inl
    ((Path.trans_range _ _).superset (Or.inl ⟨t,h⟩))))
  have rightOff (t : I) : q t ≠ z := fun h => oldOff ((Path.trans_range _ _).superset (Or.inr ⟨t,h⟩))
  have same := windingOfLoop_replaceMiddle K p s branch q seamInside (fun t => insideBranch (mem_range_self t))
    zOff leftOff rightOff oldOff newOff
  exact (windingOfLoop_congr readNew _ _).trans (same.symm.trans readable.symm)

end BasedRimWord
end PlanarHom.MultiGraph
