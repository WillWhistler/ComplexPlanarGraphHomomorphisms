module

public import SymPlGH.Problem.BlackFace.BlackFaceSplitWithCopy

/-!
# The action of the COPY-centred splitter on a fixed fine colour

The one shared centre reads the incoming class coefficient at
that fine colour. Both class outputs keep their independent pins,
and the two fine outputs each have the original fixed colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {grade : R.PortCurrent} {n : ℕ}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable
    (unit : MarkedRectangularOperator R one[side] one[side] one[0] one[0])
    (keep : MarkedRectangularOperator R one[side] one[side]
      one[-checkerboardWorkCurrent grade (n+1)] one[-checkerboardWorkCurrent grade (n+1)])
    (first : MarkedRectangularOperator R one[side] one[side] one[grade] one[grade])
    (last : MarkedRectangularOperator R one[side] one[side]
      one[checkerboardWorkCurrent grade n] one[checkerboardWorkCurrent grade n])
    (unitScale keepScale : P.field.K)
    (unitRead : ∀ x z : Fin l ⊕ Fin r, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then unitScale else 0)
    (keepRead : ∀ x z : Fin l ⊕ Fin r, keep.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then keepScale else 0)

end SymPlGH.TwoSorted.MarkedRectangularOperator
