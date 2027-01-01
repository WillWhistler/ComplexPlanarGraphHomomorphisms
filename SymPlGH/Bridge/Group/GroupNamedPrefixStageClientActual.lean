module

public import SymPlGH.Bridge.Group.GroupNamedSelectedPrefixStageSourcePrinter
public import SymPlGH.Bridge.Group.GroupActualPartialPassageRecordRotation
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
public import SymPlGH.Bridge.Group.GroupActualCyclicPassageCodeState
/-!
# Actual prefix-record stages as source-paid client states

The fixed named stage client acts on a proof-erased two-port gadget.
At a valid stage of the actual prefix assembly, its physical width
and ordered gadget are the state of that client. The prepared readout
host's encoded item bound is retained explicitly.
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

end SymPlGH.Bridge
