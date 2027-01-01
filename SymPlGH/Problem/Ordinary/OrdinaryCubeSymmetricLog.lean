module

public import SymPlGH.Problem.Ordinary.OrdinarySymmetricIsingContinuation
public import SymPlGH.Problem.Ordinary.OrdinaryCubeLogAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# Symmetric entrywise logarithms in the physical cube

The positive symmetric tests give the disagreement basis on
the selected cube. Scalar normalization leaves exactly the
layer weights supplied by the tied positive parameter space.
-/

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor tensor_pos W)
open scoped BigOperators Classical Matrix

variable {q k d : ℕ} (P : Presentation q) (e : Fin q ≃ Fin k × Cube d)

/-- A constant plus weighted coordinate disagreements. -/
def cubeDisagreementLog (c : ℝ) (β : Fin d → ℝ) : Matrix (Cube d) (Cube d) ℝ :=
  Matrix.of fun x y => c + ∑ h, if x h = y h then 0 else β h

variable [Nonempty (Fin q)]

end SymPlGH.GHStatement
