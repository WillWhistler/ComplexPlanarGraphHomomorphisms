module

public import SymPlGH.Core.Code.CodeDiagramCoordinatePermutations

/-!
# Marked equality filters for coordinate COPY diagrams

The normalized COPY and vacuum maps give diagonal equality and pinning
filters. Exchange moves these tests to arbitrary positions of a word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix
open Equiv

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Pointwise COPY, its unit, the selected coordinate, and ordinary
exchange in the ordered tensor powers of the coordinate space. -/
def coordinateCopySeed (point : C) : CodeDiagramSeed C where
  mul y x := if x 0 = x 1 ∧ y 0 = x 0 then 1 else 0
  unit _ _ := 1
  vacuum y _ := if y 0 = point then 1 else 0
  exchange := CodeDiagramSeed.coordinateWirePermutation 2 (swap 0 1)

variable (point : C)

end SymPlGH
