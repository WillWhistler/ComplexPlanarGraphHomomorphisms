module

public import PlanarHom.CubeDirections
public import SymPlGH.Core.Finite.FiniteTupleKronecker
/-!
# Weights on Boolean support rectangles

On a coordinate box each elementary square tests the change in
one coordinate while the other one varies. Vanishing square
minors gives a product weight on the entire cube, with zeros off
the box.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube flip_apply_ne flip_apply_same)
open SymPlGH
open scoped Classical BigOperators

local notation "flipBit" => PlanarHom.Boolean.flip

variable {d : ℕ} {K : Type*} [Field K]

end SymPlGH.IsingProbes
