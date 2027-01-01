module

public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition

/-!
# Exact chart and value of one physical host seam

Identifying the two singleton left-shore assignments uses the
original inclusion chart at both ends and contributes field unit one.
The host seam is an identification of colour coordinates in the
contraction, with no inserted marked graph.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical BigOperators

variable {l r : ℕ}

local notation "Pins" => (Fin 1 → Fin l ⊕ Fin r)
local notation "left" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin l ↪ Fin l ⊕ Fin r)

/-- Print the original single left host colour on its only lane. -/
abbrev physicalLeftHostPin : Fin l ↪ Pins := singleHostNumbering left

/-- The occupied chart on both ends of the direct physical host. -/
abbrev physicalLeftHostChart : Matrix Pins (Fin l) ℂ := physicalPinChart physicalLeftHostPin

end SymPlGH.TwoSorted.NativeSourceOneRoster
