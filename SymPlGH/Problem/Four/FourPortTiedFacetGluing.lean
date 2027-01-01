module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SymPlGH.Core.Finite.FiniteProductFactorProportional
public import SymPlGH.Problem.Four.FourPortEvenFacetGluing
public import SymPlGH.Problem.Four.FourPortConstantLeg

/-!
# Glue pinned products across all tie groups

At a fixed port, all slices in a group have one common bit. Overlap
of two such restrictions compares the slice factors independently.
The resulting products agree on all of these restrictions after a
single normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical

variable {G K : Type} [Field K] {d : ℕ}

/-- The product over the tie groups of the group factors. -/
def fourPortTiedProduct (group : Fin d → G) (factor : G → Cube 4 → K) (s : Fin d → Cube 4) : K :=
  ∏ i, factor (group i) (s i)

end SymPlGH.SheetSelector
