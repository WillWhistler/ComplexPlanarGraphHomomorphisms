module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthHorizontalMachine
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentSwap

/-!
# Source-paid adjacent crossing at every cable width

A single fixed-palette two-wire crossing code is part of the public input.
Two unary lengths specify the identity rows placed to its left and right.
The machine prints their complete actual horizontal product, so the
crossing label and all structural strands are paid for by the input.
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

/-- The public input consists of two unary identity widths and one
complete actual crossing code, including its checked operator width. -/
noncomputable def actualPaletteAdjacentGeneratorProgramRawBacked
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × ℕ) × ActualPaletteAnyWidthOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let NN := prodBitEncoding N N
  let Input := prodBitEncoding NN A
  let widths : Program _ _ Input NN := projectFirst NN A
  let left : Program _ _ Input N :=
    (projectFirst N N).comp widths
  let right : Program _ _ Input N :=
    (projectSecond N N).comp widths
  let crossing : Program _ _ Input A := projectSecond NN A
  let identity := actualPaletteAnyWidthIdentityProgramRawBacked
    palette signatureEncoding
  let horizontal :=
    actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked
      palette signatureEncoding
  let first := horizontal.comp ((identity.comp left).fanout crossing)
  exact horizontal.comp (first.fanout (identity.comp right))

/-- The raw-backed adjacent generator program writes the adjacent generator boundary. -/
@[simp] theorem actualPaletteAdjacentGeneratorProgramRawBacked_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left right : ℕ)
    (crossing : ActualPaletteAnyWidthOperator palette) :
    ((actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run ((left, right), crossing)).val =
      AnyWidthOperator.horizontalJuxtapose
        (AnyWidthOperator.horizontalJuxtapose
          (⟨left, OrderedGadget.identity F d left⟩ :
            AnyWidthOperator F d) crossing.val)
        (⟨right, OrderedGadget.identity F d right⟩ :
          AnyWidthOperator F d) := rfl

/-- If the supplied complete actual crossing code has width two and the
claimed weighted-swap reading, the uniform machine's actual output has
the exact adjacent weighted-swap matrix at width `(left + 2) + right`.
The original crossing code, including every palette label, is source paid. -/
theorem actualPaletteAdjacentGeneratorProgramRawBacked_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight) :
    let input : ActualPaletteAnyWidthOperator palette :=
      ⟨⟨2, crossing⟩, hactual⟩
    let output := (actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run ((left, right), input)
    output.val.1 = (left + 2) + right ∧
      output.val.2.operatorMatrix =
        adjacentWeightedSwapMatrix left right weight := by
  dsimp only
  constructor
  · rfl
  · change
      (OrderedGadget.horizontalJuxtapose
        (OrderedGadget.horizontalJuxtapose
          (OrderedGadget.identity F d left) crossing)
        (OrderedGadget.identity F d right)).operatorMatrix =
          adjacentWeightedSwapMatrix left right weight
    rw [rectangularOperatorMatrix_square] at hmatrix
    ext row column
    rw [OrderedGadget.operatorMatrix_horizontalJuxtapose,
      OrderedGadget.operatorMatrix_horizontalJuxtapose,
      OrderedGadget.operatorMatrix_identity,
      OrderedGadget.operatorMatrix_identity,
      hmatrix]
    rfl

end SymPlGH.Bridge
