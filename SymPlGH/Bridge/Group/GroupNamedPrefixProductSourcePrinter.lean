module

public import SymPlGH.Bridge.Group.GroupNamedProductSourceCapFromTensor
public import SymPlGH.Bridge.Group.GroupNamedProductCappedFold
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupNamedProductStepCount
public import SymPlGH.Bridge.Group.GroupNamedPrefixStagePairedSourceCap
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageCapInputClientActual
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageIndexProgram
/-!
# Source-paid product fold after all proper-prefix records

The original complete tensor code supplies the prefix-record
circuit, a unary cap for all product prefixes, and the unary number
of physical merges. The product printer uses the fixed actual box.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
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
