module

public import SymPlGH.Bridge.Group.GroupCopyDerivativeSummedEffect
public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramActual
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Core.Finite.FiniteGroupCopyMarkGraphMatrices
/-!
# Full-cable derivative sum from a physical translation map

The cable alphabet is identified with a finite additive group. A
uniform cable source, the four-translate map and the two actual mark
effects give the full derivative sum on the ordered `[a,b]` boundary.
The local physical scalar is retained in the table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d width : ℕ}
variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {palette : Palette F d}

/-- Addition transported to the full ordered cable alphabet. -/
def groupedCableAdd
    (grouped : (Fin width → Domain d) ≃ A)
    (first second : Fin width → Domain d) :
    Fin width → Domain d :=
  grouped.symm (grouped first + grouped second)

omit [Fintype A] in
/-- The grouped cable addition adds the grouped values. -/
@[simp] theorem groupedCableAdd_apply
    (grouped : (Fin width → Domain d) ≃ A)
    (first second : Fin width → Domain d) :
    grouped (groupedCableAdd grouped first second) =
      grouped first + grouped second := by
  simp [groupedCableAdd]

end SymPlGH.Bridge
