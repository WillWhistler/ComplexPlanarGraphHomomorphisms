module

public import SymPlGH.Bridge.Group.GroupNamedSelectedPrefixStageCapInputPrinter
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageCappedFold
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupActualPrefixRecordSourceBound
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageSourceCap
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageClientActual

/-!
# One source-bounded actual prefix-record stage

The initial circle-free tensor code bounds all charged-passage
prefixes. Supplying that cap to the selected-stage client makes the
actual recurrence exact without an item bound on the prepared host.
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

end SymPlGH.Bridge
