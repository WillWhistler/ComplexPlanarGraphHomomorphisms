module

public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthOperatorMachine
public import SymPlGH.Diagram.OrderedGadgetVerticalOperator

/-!
# Uniformly typed vertical composition

The two operators share one width in the input type. The binary word carries
the complete encoding of each operator, including its checked unary width.
Their code-level composition is the nested middle-pair
closure. This module states its planarity and matrix laws without fixing the
width at declaration time. A single standard machine for all widths is a
separate endpoint.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A pair of operators with one shared, input-selected width. -/
def AnyWidthVerticalInput (R : Type) (d : ℕ) :=
  Σ width : ℕ,
    OrderedGadget R d (width + width) ×
      OrderedGadget R d (width + width)

/-- Expose both inputs in the checked-width operator format. -/
def AnyWidthVerticalInput.toOperatorPair
    (input : AnyWidthVerticalInput R d) :
    AnyWidthOperator R d × AnyWidthOperator R d :=
  (⟨input.1, input.2.1⟩, ⟨input.1, input.2.2⟩)


set_option maxHeartbeats 600000 in
/-- The two complete operator words form a decodable input. The decoder
checks that their separately encoded unary widths agree. -/
noncomputable def anyWidthVerticalInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthVerticalInput R d) := by
  classical
  let raw := prodBitEncoding
    (anyWidthOperatorBitEncoding signatureEncoding)
    (anyWidthOperatorBitEncoding signatureEncoding)
  exact {
    encode := fun input => raw.encode input.toOperatorPair
    decode := fun bits => do
      let (first, second) ← raw.decode bits
      if hwidth : first.1 = second.1 then
        some ⟨first.1,
          (first.2,
            second.2.castPortCount
              (congrArg (fun width => width + width)
                hwidth.symm))⟩
      else none
    decode_encode := by
      rintro ⟨width, ⟨first, second⟩⟩
      dsimp only [AnyWidthVerticalInput.toOperatorPair]
      rw [raw.decode_encode]
      simp [castPortCount]
  }

/-- The bit encoding of a vertical composition input encodes its two operators as a pair. -/
@[simp] theorem anyWidthVerticalInputBitEncoding_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthVerticalInput R d) :
    (anyWidthVerticalInputBitEncoding
      signatureEncoding).encode input =
      (prodBitEncoding
        (anyWidthOperatorBitEncoding signatureEncoding)
        (anyWidthOperatorBitEncoding signatureEncoding)).encode
          input.toOperatorPair := rfl

/-- Glue the middle operator blocks from the centre outward. -/
def AnyWidthVerticalInput.verticalCompose
    (input : AnyWidthVerticalInput R d) :
    AnyWidthOperator R d :=
  ⟨input.1, input.2.1.verticalCompose input.2.2⟩

/-- Each joined wire removes at least three shape-table items. This is the
structural decrease used when bounding a uniform closure loop. -/
theorem AnyWidthVerticalInput.itemCount_verticalCompose
    (input : AnyWidthVerticalInput R d) :
    input.verticalCompose.2.itemCount + 3 * input.1 ≤
      input.2.1.itemCount + input.2.2.itemCount :=
  OrderedGadget.itemCount_verticalCompose_add_three_mul_le
    input.2.1 input.2.2

/-- The concrete composition is matrix multiplication in the established
column and reversed-row boundary convention. -/
theorem AnyWidthVerticalInput.operatorMatrix_verticalCompose
    [CommSemiring R]
    (input : AnyWidthVerticalInput R d) :
    input.verticalCompose.2.operatorMatrix =
      input.2.2.operatorMatrix * input.2.1.operatorMatrix :=
  OrderedGadget.operatorMatrix_verticalCompose input.2.1 input.2.2

/-- Planarity of both input operators, erased from the binary word. -/
def PlanarAnyWidthVerticalInput (R : Type) (d : ℕ) :=
  {input : AnyWidthVerticalInput R d //
    input.2.1.IsComponentwiseOuterPlane ∧
      input.2.2.IsComponentwiseOuterPlane}

/-- The planar input uses precisely the unrefined input bytes. -/
noncomputable def planarAnyWidthVerticalInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarAnyWidthVerticalInput R d) :=
  BitEncoding.restrict
    (anyWidthVerticalInputBitEncoding signatureEncoding)
    (fun input =>
      input.2.1.IsComponentwiseOuterPlane ∧
        input.2.2.IsComponentwiseOuterPlane)

/-- Nested adjacent closure returns a certified planar operator. -/
def PlanarAnyWidthVerticalInput.verticalCompose
    (input : PlanarAnyWidthVerticalInput R d) :
    PlanarAnyWidthOperator R d :=
  ⟨input.val.verticalCompose,
    OrderedGadget.verticalCompose_isComponentwiseOuterPlane
      input.val.2.1 input.val.2.2
      input.property.1 input.property.2⟩

/-- The matrix law is unchanged by the erased planarity certificate. -/
theorem PlanarAnyWidthVerticalInput.operatorMatrix_verticalCompose
    [CommSemiring R]
    (input : PlanarAnyWidthVerticalInput R d) :
    input.verticalCompose.val.2.operatorMatrix =
      input.val.2.2.operatorMatrix *
        input.val.2.1.operatorMatrix :=
  input.val.operatorMatrix_verticalCompose

/-- The same item-count decrease holds on the certified planar input. -/
theorem PlanarAnyWidthVerticalInput.itemCount_verticalCompose
    (input : PlanarAnyWidthVerticalInput R d) :
    input.verticalCompose.val.2.itemCount + 3 * input.val.1 ≤
      input.val.2.1.itemCount + input.val.2.2.itemCount :=
  input.val.itemCount_verticalCompose

end SymPlGH.Diagram.OrderedGadget
