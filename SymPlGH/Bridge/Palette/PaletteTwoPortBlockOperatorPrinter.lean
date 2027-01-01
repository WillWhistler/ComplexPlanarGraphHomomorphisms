module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveJoinStepPrinter
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid two-port physical operator application

The two-input case of the actual positive-to-negative bundle uses two
adjacent pair closures. This printer appends one fixed actual operator
code to the input host code, closes both pairs, and prints the exact
complete raw-backed result.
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

private theorem productBoxWord_eq_opposite :
    productBoxWord = oppositeParallelWord 2 1 := by
  funext i
  fin_cases i <;> simp [productBoxWord, oppositeParallelWord]

end SymPlGH.Bridge
