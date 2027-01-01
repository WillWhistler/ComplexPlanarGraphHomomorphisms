module

public import SymPlGH.Problem.PuncturedPlaneRegion
public import SymPlGH.Problem.Arc.ArcSweepFaceAccess

/-!
# Paths inside a swept cell avoid finitely many marked points

The owner can approach its physical gate within the open cell while
avoiding the exposed vacuum points.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Removing finitely many points from a preconnected open plane set leaves it preconnected. -/
theorem IsPreconnected.diff_finite_planePoints {U points : Set Plane}
    (connected : IsPreconnected U) (openU : IsOpen U) (finite : points.Finite) :
    IsPreconnected (U \ points) := by
  induction points, finite using Set.Finite.induction_on with
  | empty => simpa using connected
  | @insert p rest _ finiteRest ih =>
    have read : U \ Insert.insert p rest = (U \ rest) \ {p} := by
      ext x
      simp only [mem_sdiff,mem_insert_iff,not_or,mem_singleton_iff]
      tauto
    rw [read]
    by_cases live : p ∈ U \ rest
    · exact IsPreconnected.diff_planePoint ih (openU.sdiff finiteRest.isClosed) live
    · have noEffect : (U \ rest) \ {p} = U \ rest := by
        apply subset_antisymm sdiff_subset
        intro x hx
        exact ⟨hx,fun eq => live ((mem_singleton_iff.mp eq) ▸ hx)⟩
      rwa [noEffect]

end PlanarHom.MultiGraph
