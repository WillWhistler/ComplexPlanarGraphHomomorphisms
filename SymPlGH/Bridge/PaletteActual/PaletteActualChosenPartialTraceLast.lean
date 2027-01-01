module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedLabelWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualPartialTraceLastProgram

/-!
# Chosen palette labels through one physical last-wire trace

Tracing the final matched input/output ports removes two boundary
flags and no vertices. A chosen standard palette certificate therefore
survives exactly, including its ordered palette-label stream.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- The partial trace of the last wire of a chosen operator. -/
noncomputable def ChosenActualFixedWidthOperator.partialTraceLast
    {palette : Palette F d} {width : ℕ}
    (entry : ChosenActualFixedWidthOperator palette (width + 1)) :
    ChosenActualFixedWidthOperator palette width := {
  actual := ⟨entry.actual.val.partialTraceLast,
    palette_partialTraceLast_mem palette entry.actual.val
      entry.actual.property⟩
  certificate := entry.certificate.partialTraceLast entry.standard
  standard := PaletteFlagGadget.partialTraceLast_isStandard
    entry.certificate entry.standard }

/-- Tracing out the last port keeps the label words. -/
theorem ChosenActualFixedWidthOperator.partialTraceLast_labelWords
    {palette : Palette F d} {width : ℕ}
    (entry : ChosenActualFixedWidthOperator palette (width + 1)) :
    entry.partialTraceLast.labelWords = entry.labelWords :=
  PaletteFlagGadget.partialTraceLast_labelWords entry.certificate
    entry.standard

end SymPlGH.Bridge
