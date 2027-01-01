module

public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetTraceAllAnyWidthMachine

/-!
# Source-paid complete trace of an actual palette operator

The unary operator width and complete fixed-palette diagram are the
public input. The raw fold is a standard TM2 that closes all
input/output wire pairs. The same palette, planarity and standard
boundary certificates survive, including any free circles.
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

/-- A closed actual fixed-palette gadget. The output encoding stores
its complete raw-backed code and erases the actualness proof. -/
def ActualPaletteClosedGadget (palette : Palette F d) :=
  {gadget : OrderedGadget F d 0 //
    gadget ∈ (paletteRectangularGadgetClass palette).allowed 0 0}

/-- The bit encoding of `ActualPaletteClosedGadget palette`. -/
noncomputable def actualPaletteClosedGadgetBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPaletteClosedGadget palette) :=
  BitEncoding.restrict (rawBackedBitEncoding signatureEncoding) _

/-- One standard TM2 prints the complete actual scalar diagram of a
source-paid actual operator, at its encoded unary width. -/
noncomputable def actualPaletteTraceAllProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteAnyWidthOperator palette)
      (ActualPaletteClosedGadget palette)
      (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding)
      (actualPaletteClosedGadgetBitEncoding palette signatureEncoding) := by
  let raw := anyWidthTraceAllProgramRawBacked signatureEncoding
  let restricted := raw.restrictInput (predicate :=
    fun operator : AnyWidthOperator F d =>
      operator.2 ∈ (paletteRectangularGadgetClass palette).allowed
        operator.1 operator.1)
  exact restricted.certifyOutput (by
    intro input
    change OrderedGadget.traceAll input.val.1 input.val.2 ∈
      (paletteRectangularGadgetClass palette).allowed 0 0
    exact palette_traceAll_mem palette input.val.2 input.property)

/-- The trace program prints the complete trace of an actual palette operator. -/
@[simp] theorem actualPaletteTraceAllProgram_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (operator : ActualPaletteAnyWidthOperator palette) :
    ((actualPaletteTraceAllProgram palette
      signatureEncoding).run operator).val =
      OrderedGadget.traceAll operator.val.1 operator.val.2 := rfl

/-- On an actual diagonal operator, the complete source-paid trace
returns the total sum of its table, with the supplied scalar intact. -/
theorem actualPaletteTraceAllProgram_diagonal_value
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (operator : ActualPaletteAnyWidthOperator palette)
    (table : (Fin operator.val.1 → Domain d) → F)
    (scalar : F)
    (hdiagonal : operator.val.2.operatorMatrix =
      scalar • Matrix.diagonal table) :
    ((actualPaletteTraceAllProgram palette
      signatureEncoding).run operator).val.evaluate Fin.elim0 =
      scalar * ∑ assignment : Fin operator.val.1 → Domain d,
        table assignment := by
  change (OrderedGadget.traceAll operator.val.1
    operator.val.2).evaluate Fin.elim0 = _
  rw [OrderedGadget.evaluate_traceAll_eq_sum, hdiagonal]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq]
  rw [Finset.mul_sum]
  simp only [smul_eq_mul]

end SymPlGH.Bridge
