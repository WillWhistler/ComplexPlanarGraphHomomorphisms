module

public import SymPlGH.Problem.RedexDiskSeamArc

/-!
# Parametrize a named Jordan arc in the original plane

Restricting its Euclidean witness to the unit interval gives a
simple path with the same endpoints and the same point set.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Read a literal Jordan arc as a simple native path. -/
theorem exists_path_of_isArcBetween {p q : Plane} {A : Set Plane}
    (arc : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q)) :
    ∃ P : Path p q, Function.Injective P ∧ range P = A := by
  obtain ⟨f,continuous,simple,read,left,right⟩ := arc
  let P : Path p q := {
    toContinuousMap := ⟨fun t : I => euclideanCoordinates.symm (f t),
      euclideanCoordinates.symm.continuous.comp (continuousOn_iff_continuous_domRestrict.mp continuous)⟩
    source' := congrArg euclideanCoordinates.symm left
    target' := congrArg euclideanCoordinates.symm right }
  have oneToOne : Function.Injective P := by
    intro t s h
    exact Subtype.ext (simple t.prop s.prop (euclideanCoordinates.symm.injective h))
  refine ⟨P,oneToOne,?_⟩
  apply euclideanCoordinates.injective.image_injective
  rw [← read]
  apply Set.Subset.antisymm
  · rintro z ⟨_,⟨t,rfl⟩,h⟩
    exact ⟨t,t.prop,(euclideanCoordinates.apply_symm_apply (f t)).symm.trans h⟩
  · rintro z ⟨t,inI,rfl⟩
    exact ⟨P ⟨t,inI⟩,mem_range_self (⟨t,inI⟩ : I),euclideanCoordinates.apply_symm_apply (f t)⟩

end PlanarHom.MultiGraph
