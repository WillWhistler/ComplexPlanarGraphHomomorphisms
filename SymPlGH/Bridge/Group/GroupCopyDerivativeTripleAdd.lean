module

public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
/-!
# Actual three-input cable addition

Two actual binary cable additions make the ordered physical map
`[x,a,b] ↦ (x+a)+b`. The full matrix is a single delta with the
square of the addition scalar. This is the arithmetic branch of the
four-translate map.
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

/-- Actual binary addition on one ordered pair of full cables. -/
structure ActualCableAddition
    (palette : Palette F d)
    (combine : (Fin width → Domain d) →
      (Fin width → Domain d) → (Fin width → Domain d)) where
  code : OrderedGadget F d ((width + width) + width)
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed (width + width) width
  scalar : Fˣ
  table : ∀ (first second output : Fin width → Domain d),
    code.rectangularOperatorMatrix output (Fin.append first second) =
      if output = combine first second then (scalar : F) else 0

end SymPlGH.Bridge
