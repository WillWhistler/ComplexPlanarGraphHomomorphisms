module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthOperatorMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Uniform horizontal placement of actual fixed-palette operators

The public input pays for both complete checked-width gadget words. The
arbitrary-width horizontal machine is restricted to actual
standard-shore palette gadgets, and its output is certified actual.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Side-by-side composition preserves every part of the actual palette
certificate, including the standard input/output boundary shores. -/
def ActualPaletteAnyWidthOperator.horizontalJuxtapose
    {palette : Palette F d}
    (first second : ActualPaletteAnyWidthOperator palette) :
    ActualPaletteAnyWidthOperator palette := by
  refine ⟨first.val.horizontalJuxtapose second.val, ?_⟩
  obtain ⟨hfirstPlanar, firstCert, hfirstStandard⟩ := first.property
  obtain ⟨hsecondPlanar, secondCert, hsecondStandard⟩ := second.property
  exact ⟨AnyWidthOperator.horizontalJuxtapose_planar
      first.val second.val hfirstPlanar hsecondPlanar,
    ⟨firstCert.horizontalJuxtapose secondCert,
      PaletteFlagGadget.isStandard_horizontalJuxtapose
        firstCert secondCert hfirstStandard hsecondStandard⟩⟩

/-- One standard TM2 juxtaposes two source-paid actual palette operators
at arbitrary independently encoded widths. -/
noncomputable def actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        ActualPaletteAnyWidthOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let O := anyWidthOperatorBitEncoding signatureEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let first : Program _ _ (prodBitEncoding A A) O :=
    (Program.eraseSubtype O _).comp (projectFirst A A)
  let second : Program _ _ (prodBitEncoding A A) O :=
    (Program.eraseSubtype O _).comp (projectSecond A A)
  let raw :=
    (anyWidthHorizontalJuxtaposeProgramRawBacked
      signatureEncoding).comp (first.fanout second)
  exact raw.certifyOutput (fun input => by
    change (input.1.val.horizontalJuxtapose input.2.val).2 ∈
      (paletteRectangularGadgetClass palette).allowed
        (input.1.val.1 + input.2.val.1)
        (input.1.val.1 + input.2.val.1)
    exact (ActualPaletteAnyWidthOperator.horizontalJuxtapose
      input.1 input.2).property)

/-- The horizontal juxtaposition program returns the horizontal juxtaposition of the two operators. -/
@[simp] theorem actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (first second : ActualPaletteAnyWidthOperator palette) :
    ((actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked palette
      signatureEncoding).run (first, second)).val =
        first.val.horizontalJuxtapose second.val := by
  rfl

/-- The raw output has the exact tensor-product matrix reading, with no
change of ordered cable coordinates. -/
theorem actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (first second : ActualPaletteAnyWidthOperator palette)
    (row column : Fin (first.val.1 + second.val.1) → Domain d) :
    ((actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked palette
      signatureEncoding).run (first, second)).val.2.operatorMatrix
        row column =
      first.val.2.operatorMatrix
        (row ∘ Fin.castAdd second.val.1)
        (column ∘ Fin.castAdd second.val.1) *
      second.val.2.operatorMatrix
        (row ∘ Fin.natAdd first.val.1)
        (column ∘ Fin.natAdd first.val.1) := by
  change (first.val.2.horizontalJuxtapose second.val.2).operatorMatrix
      row column = _
  exact OrderedGadget.operatorMatrix_horizontalJuxtapose
    first.val.2 second.val.2 row column

end SymPlGH.Bridge
