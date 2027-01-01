module

public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import SymPlGH.Problem.Checkerboard.CheckerboardLeafPetalDisk

/-!
# Fill the literal edge curves of a directed simple cycle

The original edge and its complementary arc cover the entire
cycle. They meet only at their two named endpoints, so the same
curve bounds an ambient disc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn Set unitInterval

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G) (D : PlaneDrawing G)

/-- A simple original plane path is an arc with its literal
endpoints in the Euclidean coordinate model. -/
theorem path_isArcBetween {x y : Plane} (path : Path x y) (simple : Function.Injective path) :
    Schoenflies.IsArcBetween (euclideanCoordinates '' range path) (euclideanCoordinates x) (euclideanCoordinates y) := by
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let map := fun s : ℝ => euclideanCoordinates (path (clip s))
  have cont : Continuous map := by dsimp only [map,clip]; fun_prop
  refine ⟨map,cont.continuousOn,?_,?_,?_,?_⟩
  · intro s sIn t tIn same
    have coincide := congrArg Subtype.val (simple (euclideanCoordinates.injective same))
    simpa only [clip,Set.projIcc_of_mem zero_le_one sIn,Set.projIcc_of_mem zero_le_one tIn] using coincide
  · ext z
    constructor
    · rintro ⟨s,_,rfl⟩
      exact ⟨_,⟨clip s,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,t.property,by simp [map,clip]⟩
  · have zero : clip 0 = 0 := projIcc_eq_zero.mpr le_rfl
    simp [map,zero]
  · have one : clip 1 = 1 := projIcc_eq_one.mpr le_rfl
    simp [map,one]

end PlanarHom.MultiGraph.DirectedSimpleCycle
