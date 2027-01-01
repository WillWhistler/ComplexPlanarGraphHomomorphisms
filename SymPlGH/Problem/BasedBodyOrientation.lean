module

public import SymPlGH.Problem.Body.BodyGraftWinding

/-!
# Keep a common orientation while growing one original body

The based loop reads its signed winding about any point inside the
actual old disk. Substituting the branch through its genuine cap
gives the same signed winding on the new body.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval Metric PlaneOrientation

variable {A : Type} {point : A → Plane} {common : Set Plane} {base : Plane}
variable {before after : List A} {H K L : Plane ≃ₜ Plane}

/-- The direction of the literal based rim in its actual disk. -/
def HasWinding (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before)
    (sign : ℤ) : Prop :=
  ∀ z ∈ interior (homeomorphicClosedDisk H), ∀ outside : z ∉ range W.path,
    windingOfLoop W.path z outside = sign

private theorem winding_of_chart
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before)
    (K : Plane ≃ₜ Plane) (b : Circle)
    (region : homeomorphicClosedDisk K = homeomorphicClosedDisk H)
    (walk : ∀ t : I, roundRimTraversal K b t = W.path t)
    {z : Plane} (inside : z ∈ interior (homeomorphicClosedDisk H)) (away : z ∉ range W.path) :
    windingOfLoop W.path z away = planeSign K := by
  have off : z ∉ range (roundRimTraversal K b) := fun ⟨t,h⟩ => away ⟨t,(walk t).symm.trans h⟩
  have w := boundaryPathWinding_roundRim_inside K b z
    (region.symm ▸ inside : z ∈ interior (homeomorphicClosedDisk K))
  have compare := boundaryPathWinding_eq_of_reparam (roundRimTraversal K b) W.path.toContinuousMap
    ((roundRimTraversal_one K b).trans (roundRimTraversal_zero K b).symm)
    (W.path.target.trans W.path.source.symm) z off away (ContinuousMap.id I) rfl rfl walk
  exact compare.symm.trans w

/-- An actual chart tracing the based rim supplies its winding. -/
theorem hasWinding_of_chart
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before)
    (K : Plane ≃ₜ Plane) (b : Circle)
    (region : homeomorphicClosedDisk K = homeomorphicClosedDisk H)
    (walk : ∀ t : I, roundRimTraversal K b t = W.path t) : W.HasWinding (planeSign K) :=
  fun _ inside away => W.winding_of_chart K b region walk inside away

/-- Any new chart of the same old body tracing the literal rim
has that rim's orientation. -/
theorem planeSign_eq_of_traversal
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before)
    (K : Plane ≃ₜ Plane) (b : Circle)
    (region : homeomorphicClosedDisk K = homeomorphicClosedDisk H)
    (walk : ∀ t : I, roundRimTraversal K b t = W.path t)
    {sign : ℤ} (signed : W.HasWinding sign) : planeSign K = sign := by
  have centre : H 0 ∈ interior (homeomorphicClosedDisk H) := by
    rw [homeomorphicClosedDisk_interior_eq]
    exact ⟨0,mem_ball_self zero_lt_one,rfl⟩
  have away : H 0 ∉ range W.path := fun hit => (W.boundary ▸ hit :
    H 0 ∈ frontier (homeomorphicClosedDisk H)).2 centre
  exact (W.winding_of_chart K b region walk centre away).symm.trans (signed _ centre away)

/-- Graft along the original old cap with the same signed
orientation at every point inside the grown body. -/
theorem HasWinding.graft
    {W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base before}
    {N : BasedRimWord point common (frontier (homeomorphicClosedDisk L)) base after}
    {sign : ℤ} (signed : W.HasWinding sign)
    {u v : I} (uv : u ≤ v) (branch : Path (W.path u) (W.path v))
    (meet : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = W.path '' Icc u v)
    (thin : interior (W.path '' Icc u v) = ∅)
    (insideBranch : range branch ⊆ homeomorphicClosedDisk K)
    (oldInside : homeomorphicClosedDisk H ⊆ homeomorphicClosedDisk L)
    (firstRead : ∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter false t)) =
      W.path.subpath 0 u t)
    (middleRead : ∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter true t)) = branch t)
    (lastRead : ∀ t : I, N.path (PlaneDrawing.halfParameter true t) = W.path.subpath v 1 t) :
    N.HasWinding sign := by
  intro z atZ away
  have centre : H 0 ∈ interior (homeomorphicClosedDisk H) := by
    rw [homeomorphicClosedDisk_interior_eq]
    exact ⟨0,mem_ball_self zero_lt_one,rfl⟩
  have inherited := interior_mono oldInside centre
  have centreOff : H 0 ∉ range N.path := fun hit => (N.boundary ▸ hit :
    H 0 ∈ frontier (homeomorphicClosedDisk L)).2 inherited
  have curve := W.graft_winding N uv branch meet thin insideBranch oldInside
    firstRead middleRead lastRead centre
  have compare := N.boundaryPathWinding_eq_at_interior atZ inherited away centreOff
  exact compare.trans (curve.trans (signed _ centre _))

end PlanarHom.MultiGraph.BasedRimWord
