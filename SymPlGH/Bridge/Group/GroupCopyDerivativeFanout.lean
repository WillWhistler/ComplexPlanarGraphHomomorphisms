module

public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
public import SymPlGH.Bridge.Group.GroupCopyDerivativeTripleAdd
/-!
# Physical fanout for the four-translate derivative map

Binary copies of `a` and `b`, and a fourfold copy of `x`, send
`[a,b,x]` to `[a,a,b,b,x,x,x,x]`. The full rectangular matrix is
a delta with the fifth power of the grouped binary-copy scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d width : ℕ}
variable {palette : Palette F d}

/-- The ordered output of the derivative fanout stage. -/
def derivativeFanoutOutput
    (a b x : Fin width → Domain d) :
    Fin (((width + width) + (width + width)) +
      ((width + width) + (width + width))) → Domain d :=
  Fin.append (Fin.append (Fin.append a a) (Fin.append b b))
    (Fin.append (Fin.append x x) (Fin.append x x))

end SymPlGH.Bridge
