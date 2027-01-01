module

public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix
public import SymPlGH.Diagram.OrderedGadgetPartialTraceAnyWidthMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed actual last-wire trace

The source carries a complete fixed-palette planar operator code and
the unary width remaining after tracing its final wire. The raw
standard TM2 glues the adjacent input/output boundary ports. The
fixed-palette and standard-shore certificates are proof-erased.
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

/-- One trace of an actual standard-shore palette gadget remains an
actual standard-shore palette gadget, including a possible free circle. -/
theorem palette_partialTraceLast_mem
    (palette : Palette F d) {width : ℕ}
    (gadget : OrderedGadget F d ((width + 1) + (width + 1)))
    (hallowed : gadget ∈
      (paletteRectangularGadgetClass palette).allowed
        (width + 1) (width + 1)) :
    gadget.partialTraceLast ∈
      (paletteRectangularGadgetClass palette).allowed width width := by
  obtain ⟨hplanar, cert, hstandard⟩ := hallowed
  exact ⟨gadget.partialTraceLast_planar hplanar,
    ⟨cert.partialTraceLast hstandard,
      PaletteFlagGadget.partialTraceLast_isStandard cert hstandard⟩⟩

/-- The unary remaining width and complete positive-width actual
operator code. Its physical bytes are those of `TraceLastInput`. -/
def ActualPaletteTraceLastInput (palette : Palette F d) :=
  {input : TraceLastInput F d //
    input.2 ∈ (paletteRectangularGadgetClass palette).allowed
      (input.1 + 1) (input.1 + 1)}

/-- The bit encoding of `ActualPaletteTraceLastInput palette`. -/
noncomputable def actualPaletteTraceLastInputBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPaletteTraceLastInput palette) :=
  BitEncoding.restrict (traceLastInputBitEncoding signatureEncoding) _

/-- A standard TM2 prints the traced actual fixed-palette gadget. The
output size and time are polynomial in the entire source word, including
the unary width and all fixed-palette signature payloads. -/
noncomputable def actualPalettePartialTraceLastProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteTraceLastInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteTraceLastInputBitEncoding palette signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let raw := anyWidthPartialTraceLastProgramRawBacked signatureEncoding
  let restricted := raw.restrictInput (predicate :=
    fun input : TraceLastInput F d =>
      input.2 ∈ (paletteRectangularGadgetClass palette).allowed
        (input.1 + 1) (input.1 + 1))
  exact restricted.certifyOutput (by
    intro input
    change (input.val.2.partialTraceLast) ∈
      (paletteRectangularGadgetClass palette).allowed
        input.val.1 input.val.1
    exact palette_partialTraceLast_mem palette input.val.2 input.property)

/-- The partial trace program traces out the last port of the operator. -/
@[simp] theorem actualPalettePartialTraceLastProgram_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteTraceLastInput palette) :
    ((actualPalettePartialTraceLastProgram palette
      signatureEncoding).run input).val =
      input.val.partialTraceLast := rfl

end SymPlGH.Bridge
