module

public import SymPlGH.Bridge.Group.GroupActualPartialPassageRecordRotation
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
public import SymPlGH.Bridge.Group.GroupActualCyclicPassageCodeState
public import SymPlGH.Diagram.OrderedGadgetAnyWidthRotationIterateMachine

/-!
# Source-paid boundary cuts for selected prefix records

The selected-prefix construction moves a block of later physical
ports through the outer boundary cut and then restores it. The
uniform raw-backed rotation machine prints these cuts from the
complete gadget code and the unary block length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

omit [Field F] in
private theorem toLabelledCode_castPortCount
    {n n' : ℕ} (h : n = n')
    (gadget : OrderedGadget F d n) :
    (gadget.castPortCount h).toLabelledCode =
      gadget.toLabelledCode := by
  cases h
  rfl

end SymPlGH.Bridge
