module

public import SymPlGH.Bridge.Group.GroupNamedSelectedPrefixStageSourcePrinter
public import SymPlGH.Bridge.Group.GroupNamedReadoutPassageSourcePrinter
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageCappedFold
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupNamedRecordCableSourcePrinter
/-!
# Selected-prefix stage with a supplied passage cap

The stage reads its physical cyclic cuts from the host and stage
number. The supplied unary cap controls the charged-passage fold
inside the actual record cable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

end GroupNamedActualRecordCore

end SymPlGH.Bridge
