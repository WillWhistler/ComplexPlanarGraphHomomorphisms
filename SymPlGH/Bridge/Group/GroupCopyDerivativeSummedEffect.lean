module

public import SymPlGH.Bridge.Group.GroupCopyDerivativeTranslatedTerm

/-!
# Physical summation of the four-mark derivative term

An actual uniform source is placed after the two open `[a,b]` cables,
giving `[a,b,x]`. Composition with the four-translate mark effect
sums over `x` and leaves the ordered `[a,b]` boundary.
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
variable {mark conjugateMark : (Fin width → Domain d) → F}

/-- An actual constant-amplitude source for one full cable. -/
structure ActualUniformCableSource (palette : Palette F d) (width : ℕ) where
  code : OrderedGadget F d (0 + width)
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed 0 width
  scalar : Fˣ
  table : ∀ state : Fin width → Domain d,
    code.rectangularOperatorMatrix state
      (fun index : Fin 0 => index.elim0) = (scalar : F)

end SymPlGH.Bridge
