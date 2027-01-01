module

public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import SymPlGH.Problem.PuncturedPlaneRegion

/-!
# A complete old face boundary survives in the selected redex

For a carrier contained in the old carrier, the closed change has
only an old part. Retaining the common portions of a prescribed
old boundary puts that whole boundary in the redex.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

variable {V E : Type} {G : MultiGraph V E}

namespace PlaneDrawing

variable (D : PlaneDrawing G)

/-- If the frontier of an open connected region lies in the
selected carrier and the region misses it, that entire region
is its exact complementary component. -/
theorem component_eq_of_retained_frontier {carrier U : Set Plane} (uOpen : IsOpen U)
    (uConnected : IsPreconnected U) (clear : U ⊆ carrierᶜ) (onBoundary : frontier U ⊆ carrier)
    {x : Plane} (inU : x ∈ U) : connectedComponentIn carrierᶜ x = U := by
  refine Set.Subset.antisymm ?_ (uConnected.subset_connectedComponentIn inU clear)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset uOpen
    ⟨x,mem_connectedComponentIn (clear inU),inU⟩
  rintro z ⟨near,inComp⟩
  by_contra offU
  have onRim : z ∈ frontier U := by
    rw [frontier,uOpen.interior_eq]
    exact ⟨near,offU⟩
  exact connectedComponentIn_subset _ _ inComp (onBoundary onRim)

end PlaneDrawing
end PlanarHom.MultiGraph
