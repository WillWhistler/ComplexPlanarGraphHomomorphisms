module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Diagram.OrderedGadgetAnyWidthVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthIdentityMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Uniform fixed-palette actual operator composition

The source carries two complete checked-width gadget words. Their erased
certificates say that both are standard-shore planar gadgets over the same
fixed palette. The uniform raw-backed composition machine prints their
actual vertical composite at the input-selected width. This module is the
one-step primitive for a source-paid variable-width word compiler.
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

omit [Field F] in
private theorem verticalFold_eq_middleFold
    (width remaining : ℕ)
    (gadget : OrderedGadget F d
      (width + remaining + remaining + width)) :
    OrderedGadget.verticalFold width remaining gadget =
      OrderedGadget.middleFold width width remaining gadget := by
  induction remaining with
  | zero => rfl
  | succ remaining ih =>
      change OrderedGadget.verticalFold width remaining
          (OrderedGadget.verticalStep width remaining gadget) =
        OrderedGadget.middleFold width width remaining
          (OrderedGadget.middleStep width width remaining gadget)
      have hstep : OrderedGadget.verticalStep width remaining gadget =
          OrderedGadget.middleStep width width remaining gadget := rfl
      rw [hstep]
      exact ih _

theorem verticalCompose_eq_rectangularVerticalCompose
    (width : ℕ)
    (first second : OrderedGadget F d (width + width)) :
    first.verticalCompose second =
      first.rectangularVerticalCompose second := by
  unfold OrderedGadget.verticalCompose
    OrderedGadget.rectangularVerticalCompose
  exact verticalFold_eq_middleFold width width _

/-- An actual standard-shore square operator at its encoded width. -/
def ActualPaletteAnyWidthOperator (palette : Palette F d) :=
  {operator : AnyWidthOperator F d //
    operator.2 ∈ (paletteRectangularGadgetClass palette).allowed
      operator.1 operator.1}

/-- The actualness proof is erased; the code contains the unary width and
the complete physical gadget, including its fixed-palette label words. -/
noncomputable def actualPaletteAnyWidthOperatorBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPaletteAnyWidthOperator palette) :=
  BitEncoding.restrict
    (anyWidthOperatorBitEncoding signatureEncoding) _

/-- Two actual operators whose independently checked widths agree. -/
def ActualPaletteAnyWidthVerticalInput (palette : Palette F d) :=
  {input : AnyWidthVerticalInput F d //
    input.2.1 ∈ (paletteRectangularGadgetClass palette).allowed
        input.1 input.1 ∧
      input.2.2 ∈ (paletteRectangularGadgetClass palette).allowed
        input.1 input.1}

/-- Both complete input codes are present. The common-width and
fixed-palette proofs contribute no bits. -/
noncomputable def actualPaletteAnyWidthVerticalInputBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPaletteAnyWidthVerticalInput palette) :=
  BitEncoding.restrict
    (anyWidthVerticalInputBitEncoding signatureEncoding) _

/-- Costed actual identity at every input-selected width. Its width is
supplied in unary; no palette signature is added to the resource list. -/
noncomputable def actualPaletteAnyWidthIdentityProgramRawBacked
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program ℕ (ActualPaletteAnyWidthOperator palette)
      unaryNatBitEncoding
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  (anyWidthIdentityProgramRawBacked signatureEncoding).certifyOutput
    (fun width => (paletteRectangularGadgetClass palette).identity_mem width)

/-- The raw-backed identity program writes the identity boundary of any width. -/
@[simp] theorem actualPaletteAnyWidthIdentityProgramRawBacked_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ) :
    ((actualPaletteAnyWidthIdentityProgramRawBacked palette
      signatureEncoding).run width).val =
        (⟨width, OrderedGadget.identity F d width⟩ :
          AnyWidthOperator F d) := rfl

/-- One standard TM2 glues two source-paid actual square gadget codes at
their shared encoded width. The result is again a complete actual gadget
code, and all palette labels remain inside the public input and output. -/
noncomputable def actualPaletteAnyWidthVerticalComposeProgramRawBacked
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteAnyWidthVerticalInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteAnyWidthVerticalInputBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  ((anyWidthVerticalComposeProgramRawBacked
      signatureEncoding).restrictInput).certifyOutput
        (fun input => by
          change (input.val.2.1.verticalCompose input.val.2.2) ∈
            (paletteRectangularGadgetClass palette).allowed
              input.val.1 input.val.1
          rw [verticalCompose_eq_rectangularVerticalCompose]
          exact (paletteRectangularGadgetClass palette).compose_mem
            input.property.1 input.property.2)

/-- The raw-backed vertical composition program writes the composed boundary. -/
@[simp] theorem actualPaletteAnyWidthVerticalComposeProgramRawBacked_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteAnyWidthVerticalInput palette) :
    ((actualPaletteAnyWidthVerticalComposeProgramRawBacked palette
      signatureEncoding).run input).val =
        input.val.verticalCompose := rfl

/-- The certified physical output has the exact ordinary matrix product,
with no additional scalar or change of boundary convention. -/
theorem actualPaletteAnyWidthVerticalComposeProgramRawBacked_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteAnyWidthVerticalInput palette) :
    ((actualPaletteAnyWidthVerticalComposeProgramRawBacked palette
      signatureEncoding).run input).val.2.operatorMatrix =
        input.val.2.2.operatorMatrix *
          input.val.2.1.operatorMatrix :=
  input.val.operatorMatrix_verticalCompose

end SymPlGH.Bridge
