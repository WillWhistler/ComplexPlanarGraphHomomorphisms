module

public import SymPlGH.Problem.Planar.PlanarPottsTriangleAtEdgeWordProgram

/-!
# A factor-one Boolean NOT cell in planar three-colouring

Fix colours `0` and `2` as Boolean false and true, with colour `1` as a
reference. A vertex adjacent to the reference has exactly the two
Boolean colours. Completing its reference edge to a triangle forces the
new vertex to carry the opposite Boolean colour. The underlying map
insertion is certified by `triangleAtEdgePlanarPottsInput`, and its
physical public-word writer is `Potts.triangleAtEdgeWord`.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- The Boolean colours in a supplied three-colour frame. -/
def boolSignalColour (bit : Bool) : Fin 3 :=
  if bit then 2 else 0

/-- A Boolean signal colour is never the reference colour 1. -/
theorem boolSignalColour_ne_reference (bit : Bool) :
    boolSignalColour bit ≠ 1 := by
  cases bit <;> decide

theorem boolSignalColour_inverse (colour : Fin 3)
    (hcolour : colour ≠ 1) :
    boolSignalColour (colour = 2) = colour := by
  fin_cases colour <;> simp_all [boolSignalColour]

/-- Every colour other than the reference is exactly one Boolean state. -/
def boolSignalColourEquiv : Bool ≃ {colour : Fin 3 // colour ≠ 1} where
  toFun bit := ⟨boolSignalColour bit, boolSignalColour_ne_reference bit⟩
  invFun colour := colour.val = 2
  left_inv bit := by cases bit <;> rfl
  right_inv colour := by
    apply Subtype.ext
    exact boolSignalColour_inverse colour.val colour.property

end SymPlGH.Problem
