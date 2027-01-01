module

public import SymPlGH.Bridge.Group.GroupCopyDerivativeTripleAdd
public import SymPlGH.Bridge.Group.GroupCopyDerivativeTranslatedTerm

/-!
# Four output arithmetic block for the derivative circuit

On eight ordered input cables
`[x | x,a | x,b | x,a,b]`, actual identity and addition gates
produce `[x,x+a,x+b,(x+a)+b]`. The full matrix is a single delta
with the fourth power of the binary addition scalar.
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

/-- The ordered eight-cable input to the parallel arithmetic block. -/
def derivativeArithmeticInput
    (x a b : Fin width → Domain d) :
    Fin ((width + (width + width)) +
      ((width + width) + ((width + width) + width))) → Domain d :=
  Fin.append (Fin.append x (Fin.append x a))
    (Fin.append (Fin.append x b)
      (Fin.append (Fin.append x a) b))

end SymPlGH.Bridge
