module

public import SymPlGH.Problem.Checkerboard.CheckerboardLeafPetal
public import SymPlGH.Problem.ClosedDiskFamilies

/-!
# A filled leaf petal in the fixed track drawing

The Jordan loop comes from the actual original primal arms and
live vertex trees. The bounded fill stays away from the supplied
unbounded component of the current live carrier.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace PlanarHom.MultiGraph

/-- A Jordan loop proved in Euclidean coordinates gives the
same ambient disc in the original product plane. -/
theorem exists_ambientDiskChart_of_euclideanJordan {boundary : Set Plane}
    (jordan : Schoenflies.IsJordanCurve (euclideanCoordinates '' boundary)) :
    ∃ H : Plane ≃ₜ Plane, H '' Metric.sphere (0 : Plane) 1 = boundary := by
  obtain ⟨f,loop,exactImage⟩ := jordan
  obtain ⟨continuous,closes,injective⟩ := loop
  have same : (euclideanCoordinates.symm ∘ f) '' unitInterval = boundary := by
    calc
      _ = euclideanCoordinates.symm '' (f '' unitInterval) := (Set.image_image _ _ _).symm
      _ = euclideanCoordinates.symm '' (euclideanCoordinates '' boundary) := by rw [exactImage]
      _ = boundary := by
        rw [Set.image_image]
        simp only [ContinuousLinearEquiv.symm_apply_apply,Set.image_id']
  exact exists_ambientDiskChart_of_loop ⟨_,euclideanCoordinates.symm.continuous.comp_continuousOn continuous,
    congrArg euclideanCoordinates.symm closes,euclideanCoordinates.symm.injective.comp_injOn injective,same⟩

end PlanarHom.MultiGraph

namespace SymPlGH.Source.MapCode

open PlanarHom PlanarHom.MultiGraph

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
