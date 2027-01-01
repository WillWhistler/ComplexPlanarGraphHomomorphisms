module

public import SymPlGH.Bridge.Group.GroupCopyDerivativeFanout
public import SymPlGH.Bridge.Group.GroupCopyDerivativeArithmeticBlock

/-!
# Four-translate map from fanout, reorder and addition

The physical fanout gives `[a,a,b,b,x,x,x,x]`. One fixed actual
eight-cable reorder presents these as `[x | x,a | x,b | x,a,b]` to
the arithmetic block. Their composition constructs the exact
three-input/four-output translate map used by the summed derivative.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d width : ℕ}
variable {palette : Palette F d}
variable {combine : (Fin width → Domain d) →
  (Fin width → Domain d) → (Fin width → Domain d)}

/-- The fixed physical reorder between the fanout layout and the
four parallel arithmetic branches. Its code and complete relevant
input table are explicit; the same route works for all cable states. -/
structure ActualDerivativeEightReorder
    (palette : Palette F d) (width : ℕ) where
  code : OrderedGadget F d
    (((((width + width) + (width + width)) +
        ((width + width) + (width + width))) +
      ((width + (width + width)) +
        ((width + width) + ((width + width) + width)))))
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed
      (((width + width) + (width + width)) +
        ((width + width) + (width + width)))
      ((width + (width + width)) +
        ((width + width) + ((width + width) + width)))
  scalar : Fˣ
  table : ∀ (a b x : Fin width → Domain d)
      (row : Fin ((width + (width + width)) +
        ((width + width) + ((width + width) + width))) → Domain d),
    code.rectangularOperatorMatrix row (derivativeFanoutOutput a b x) =
      if row = derivativeArithmeticInput x a b then (scalar : F) else 0

end SymPlGH.Bridge
