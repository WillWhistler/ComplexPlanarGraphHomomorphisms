module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctWholeLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctSourceCap
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace
/-!
# Chosen labels through the source-paid distinct-instance fold

The public unary cap bounds every physical prefix. Starting from the
canonical labelled-empty identity, the capped fold therefore reaches
the chosen chronological product, whose labels are exactly the
source-paid whole-instance label row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- The identity of a width with its chosen labels. -/
noncomputable def chosenActualPaletteIdentity
    (palette : Palette F d) (width : ℕ) :
    ChosenActualFixedWidthOperator palette width := {
  actual := actualPaletteFixedWidthIdentity palette width
  certificate := PaletteFlagGadget.identity palette width
  standard := PaletteFlagGadget.identity_isStandard palette width }

/-- The chosen identity operator has no label words. -/
theorem chosenActualPaletteIdentity_labelWords
    (palette : Palette F d) (width : ℕ) :
    (chosenActualPaletteIdentity palette width).labelWords = [] :=
  paletteIdentity_labelWords_empty palette width

end SymPlGH.Bridge
