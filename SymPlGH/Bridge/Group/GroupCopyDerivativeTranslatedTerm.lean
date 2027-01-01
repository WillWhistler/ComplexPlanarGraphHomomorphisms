module

public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramActual
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Core.Finite.FiniteGroupCopyMarkGraphMatrices
/-!
# Four translated marks on one ordered three-cable input

The input boundary is `[a,b,x]`. An actual translation map with
output `[x,x+a,x+b,(x+a)+b]` feeds the ordered four-mark effect.
The result is an actual effect whose table is one derivative term,
including the translation scalar. The map is kept as an explicit
physical resource.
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

/-- The four ordered outputs needed by one second-derivative term. -/
def fourTranslateOutput
    (combine : (Fin width → Domain d) →
      (Fin width → Domain d) → (Fin width → Domain d))
    (a b x : Fin width → Domain d) :
    Fin ((width + width) + (width + width)) → Domain d :=
  Fin.append (Fin.append x (combine x a))
    (Fin.append (combine x b) (combine (combine x a) b))

/-- Exact actual translation network for the ordered four terms.
The construction of this map from copy/addition gates is a separate
gadget operation; its complete boundary table is specified here. -/
structure ActualDerivativeFourTranslateMap
    (palette : Palette F d)
    (combine : (Fin width → Domain d) →
      (Fin width → Domain d) → (Fin width → Domain d)) where
  code : OrderedGadget F d
    (((width + width) + width) +
      ((width + width) + (width + width)))
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed
      ((width + width) + width)
      ((width + width) + (width + width))
  scalar : Fˣ
  table : ∀ (a b x : Fin width → Domain d)
      (output : Fin ((width + width) + (width + width)) → Domain d),
    code.rectangularOperatorMatrix output
      (Fin.append (Fin.append a b) x) =
      if output = fourTranslateOutput combine a b x then
        (scalar : F) else 0

variable {mark conjugateMark : (Fin width → Domain d) → F}

end SymPlGH.Bridge
