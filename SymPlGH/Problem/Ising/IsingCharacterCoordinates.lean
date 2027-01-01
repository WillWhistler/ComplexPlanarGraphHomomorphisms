module

public import SymPlGH.Problem.Ising.IsingLayerFPClosure

/-!
# Coordinate tests for Boolean Ising characters

A scalar times a character on a Boolean cube is determined by its
value at zero and its values at the coordinate colours. This is the
algebraic readout used for character-form vertex weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- Product of the two-state spin characters selected by `bits`. -/
def isingCubeCharacter
    (field : ExactFieldPresentation) {layers : ℕ}
    (bits : Fin layers → Bool)
    (colour : Fin layers → Fin 2) : field.K :=
  ∏ layer : Fin layers,
    isingSpin field (colour layer) ^
      (if bits layer then 1 else 0)

/-- The zero point of the cube. -/
def isingCubeZero (layers : ℕ) : Fin layers → Fin 2 :=
  fun _ => 0

/-- Every spin character has value one at the zero colour. -/
theorem isingCubeCharacter_zero
    (field : ExactFieldPresentation) {layers : ℕ}
    (bits : Fin layers → Bool) :
    isingCubeCharacter field bits (isingCubeZero layers) = 1 := by
  simp [isingCubeCharacter, isingCubeZero, isingSpin]

end SymPlGH.GHStatement
