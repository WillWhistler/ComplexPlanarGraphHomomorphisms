module

public import SymPlGH.Diagram.OrderedGadgetRectangularVertical
public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthMachine
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Rectangular composition with input-selected widths

The input carries three unary widths and two complete gadget codes. Its
erased certificate checks that the gadget boundary counts are `a + b` and
`b + c`. The product has `a + c` boundary ports, with the proved planar
and rectangular matrix laws.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Two complete gadgets and unary copies of the input, interface and
output widths. -/
abbrev RectangularRawInput (R : Type) (d : ℕ) :=
  ((AnyWidthGadget R d × ℕ) × (AnyWidthGadget R d × ℕ)) × ℕ

/-- The first gadget has `a + b` ports and the second has `b + c` ports. -/
def RectangularRawInput.WellTyped
    (input : RectangularRawInput R d) : Prop :=
  input.1.1.1.1 = input.1.1.2 + input.1.2.2 ∧
    input.1.2.1.1 = input.1.2.2 + input.2

/-- A pair of composable rectangular gadgets at widths read from the
input word. The width proofs carry no bytes. -/
def AnyWidthRectangularInput (R : Type) (d : ℕ) :=
  {input : RectangularRawInput R d // input.WellTyped}

/-- Package two typed composable gadgets into the checked input format. -/
def AnyWidthRectangularInput.ofGadgets
    (a b c : ℕ)
    (first : OrderedGadget R d (a + b))
    (second : OrderedGadget R d (b + c)) :
    AnyWidthRectangularInput R d :=
  ⟨(((⟨a + b, first⟩, a), (⟨b + c, second⟩, b)), c),
    ⟨rfl, rfl⟩⟩

/-- The checked encoding contains both complete gadgets and all three
widths; the decoder rejects inconsistent boundary counts. -/
noncomputable def anyWidthRectangularInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthRectangularInput R d) :=
  BitEncoding.restrict
    (prodBitEncoding
      (prodBitEncoding
        (prodBitEncoding
          (anyWidthGadgetBitEncoding signatureEncoding)
          unaryNatBitEncoding)
        (prodBitEncoding
          (anyWidthGadgetBitEncoding signatureEncoding)
          unaryNatBitEncoding))
      unaryNatBitEncoding)
    RectangularRawInput.WellTyped

/-- The bit encoding of a rectangular input encodes its first gadget, widths and second gadget as
    nested pairs. -/
@[simp]
theorem anyWidthRectangularInputBitEncoding_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthRectangularInput R d) :
    (anyWidthRectangularInputBitEncoding
      signatureEncoding).encode input =
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding
            (anyWidthGadgetBitEncoding signatureEncoding)
            unaryNatBitEncoding)
          (prodBitEncoding
            (anyWidthGadgetBitEncoding signatureEncoding)
            unaryNatBitEncoding))
        unaryNatBitEncoding).encode input.val := rfl

/-- The input width of a rectangular composition request. -/
def AnyWidthRectangularInput.inputWidth
    (input : AnyWidthRectangularInput R d) : ℕ := input.val.1.1.2

/-- The interface width of a rectangular composition request. -/
def AnyWidthRectangularInput.interfaceWidth
    (input : AnyWidthRectangularInput R d) : ℕ := input.val.1.2.2

/-- The output width of a rectangular composition request. -/
def AnyWidthRectangularInput.outputWidth
    (input : AnyWidthRectangularInput R d) : ℕ := input.val.2

/-- The first complete code retyped at its checked `a + b` width. -/
def AnyWidthRectangularInput.first
    (input : AnyWidthRectangularInput R d) :
    OrderedGadget R d (input.inputWidth + input.interfaceWidth) :=
  input.val.1.1.1.2.castPortCount input.property.1

/-- The second complete code retyped at its checked `b + c` width. -/
def AnyWidthRectangularInput.second
    (input : AnyWidthRectangularInput R d) :
    OrderedGadget R d (input.interfaceWidth + input.outputWidth) :=
  input.val.1.2.1.2.castPortCount input.property.2

/-- The first gadget of the rectangular input built from two gadgets is the first of them. -/
@[simp]
theorem AnyWidthRectangularInput.first_ofGadgets
    (a b c : ℕ)
    (first : OrderedGadget R d (a + b))
    (second : OrderedGadget R d (b + c)) :
    (AnyWidthRectangularInput.ofGadgets a b c first second).first =
      first := rfl

/-- The second gadget of the rectangular input built from two gadgets is the second of them. -/
@[simp]
theorem AnyWidthRectangularInput.second_ofGadgets
    (a b c : ℕ)
    (first : OrderedGadget R d (a + b))
    (second : OrderedGadget R d (b + c)) :
    (AnyWidthRectangularInput.ofGadgets a b c first second).second =
      second := rfl

/-- Compose the checked rectangular gadgets. -/
def AnyWidthRectangularInput.verticalCompose
    (input : AnyWidthRectangularInput R d) :
    AnyWidthGadget R d :=
  ⟨input.inputWidth + input.outputWidth,
    input.first.rectangularVerticalCompose input.second⟩

/-- Structural size decreases by at least three entries per joined wire. -/
theorem AnyWidthRectangularInput.itemCount_verticalCompose
    (input : AnyWidthRectangularInput R d) :
    input.verticalCompose.2.itemCount + 3 * input.interfaceWidth ≤
      input.first.itemCount + input.second.itemCount :=
  itemCount_rectangularVerticalCompose_add_three_mul_le
    input.first input.second

/-- A rectangular input whose two retyped gadgets are planar. -/
def PlanarAnyWidthRectangularInput (R : Type) (d : ℕ) :=
  {input : AnyWidthRectangularInput R d //
    input.first.IsComponentwiseOuterPlane ∧
      input.second.IsComponentwiseOuterPlane}

/-- The planarity proof adds no encoded bytes. -/
noncomputable def planarAnyWidthRectangularInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarAnyWidthRectangularInput R d) :=
  BitEncoding.restrict
    (anyWidthRectangularInputBitEncoding signatureEncoding)
    (fun input =>
      input.first.IsComponentwiseOuterPlane ∧
        input.second.IsComponentwiseOuterPlane)

/-- Planar input gadgets yield a planar rectangular product. -/
def PlanarAnyWidthRectangularInput.verticalCompose
    (input : PlanarAnyWidthRectangularInput R d) :
    PlanarAnyWidthGadget R d :=
  ⟨input.val.verticalCompose,
    rectangularVerticalCompose_isComponentwiseOuterPlane
      input.val.first input.val.second
      input.property.1 input.property.2⟩

end SymPlGH.Diagram.OrderedGadget
