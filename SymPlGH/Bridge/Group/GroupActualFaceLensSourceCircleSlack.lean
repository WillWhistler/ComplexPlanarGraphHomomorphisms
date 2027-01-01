module

public import SymPlGH.Bridge.Group.GroupActualFaceLensFullSourceCorrect
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.CodeRawBackedSize
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
/-!
# Source-paid circle slack for the physical face lens

Isolated circles are counted as structural items but their
multiplicity is stored in binary. The original circle-free tensor
code and the fixed actual resources nevertheless give a polynomial
item allowance for both intermediate hosts. This allowance can be
added to either host's complete code size in a slack-aware fold cap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}
    {palette : Palette F d} {basis : G ≃ Domain d} {k R : ℕ}

namespace GroupNamedActualRecordCore

/-- Fixed coefficient for a quadratic bound on both source-paid
intermediate allowances. -/
def faceLensSourceItemAllowanceCoefficient
    (core : GroupNamedActualRecordCore palette basis k R) : ℕ :=
  2 * core.readout.gadget.itemCount +
    2 * faceLensPassageItemBound core.charged +
    core.box.gadget.itemCount +
    core.charged.inverseCup.gadget.itemCount + 1

end GroupNamedActualRecordCore

end SymPlGH.Bridge
