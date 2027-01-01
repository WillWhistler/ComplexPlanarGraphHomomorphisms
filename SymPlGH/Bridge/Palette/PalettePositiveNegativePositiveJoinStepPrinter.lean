module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine

/-!
# Source-paid positive-to-negative bundle step

A fixed-width bundle step changes only the complete raw-backed gadget
code: it retypes the boundary width, closes one specified adjacent
pair, and retypes the surviving width. The shore certificate is used
to justify the actual planar boundary but is not serialized.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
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

end SymPlGH.Bridge
