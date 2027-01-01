module

public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramActual
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
/-!
# Translated mark and copied uniform source for the amplitude Gram

Both are literal planar rectangular composites of the supplied actual
local codes. Their intermediate sums retain the exact ordered wire
blocks needed by the final interleaving route.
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

namespace ActualCableAmplitudeGramLocals

/-- The numerical table before using the source and copy deltas. -/
def sourceValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (first second : Fin width → Domain d) : F :=
  ∑ state : Fin width → Domain d,
    R.uniformValue state * R.copyValue state first second

end ActualCableAmplitudeGramLocals

end SymPlGH.Bridge
