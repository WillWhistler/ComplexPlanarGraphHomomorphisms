module

public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeConnected
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeCode
public import SymPlGH.Problem.Planar.PlanarPottsPendantColouring
/-!
# Certified planar two-corner edge insertion

Two distinct old corners may be joined by one edge when their rotation
targets belong to the same old face. The resulting numbered map is
connected, well formed, and has the same Euler characteristic. Its exact
three-colouring count imposes only the new endpoint inequality.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- A same-face edge insertion as an actual official planar Potts input. -/
def twoCornerPlanarPottsInput (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    PlanarPottsInput := by
  refine ⟨twoCornerEdgeMapCode input.val first second, ?_⟩
  refine ⟨twoCornerEdgeMapCode_wellFormed input.val input.property.1
      first second, ?_, ?_, ?_⟩
  · exact Nat.lt_add_right 2 input.property.2.1
  · exact twoCornerEdgeMapCode_connected input.val input.property.1
      input.property.2.2.1 first second hdistinct
  · rw [twoCornerEdgeMapCode_eulerCharacteristic
      input.val input.property.1 first second hsame]
    exact input.property.2.2.2

/-- Inserting an edge at two corners adds two darts. -/
@[simp]
theorem twoCornerPlanarPottsInput_dartCount
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    (twoCornerPlanarPottsInput input first second hdistinct hsame).val.dartCount =
      input.val.dartCount + 2 := rfl

end SymPlGH.Problem
