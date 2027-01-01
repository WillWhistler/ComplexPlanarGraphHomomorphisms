module

public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant

/-!
# Uniform adjacent closure at an input-paid offset

The source word contains a complete raw-backed gadget and a unary offset.
The decoder checks that the offset and its successor name two ports. The
machine converts the unary offset to two binary indices and uses the
any-width pair-glue TM2. Proofs of boundedness and distinctness
do not add bytes.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A complete arbitrary-width gadget and an input-paid unary offset
whose successor is still on the boundary. -/
def AnyWidthOffsetClosureRequest (R : Type) (d : ℕ) :=
  {input : AnyWidthGadget R d × ℕ // input.2 + 1 < input.1.1}

/-- The bit encoding of requests for the adjacent closure of an ordered gadget at an offset given
    in unary. -/
noncomputable def anyWidthOffsetClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthOffsetClosureRequest R d) :=
  BitEncoding.restrict
    (prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding)
    (fun input => input.2 + 1 < input.1.1)

/-- Turn the paid unary offset into an ordinary certified pair-glue
request. Both selected positions are genuine boundary ports. -/
def AnyWidthOffsetClosureRequest.toPairRequest
    (input : AnyWidthOffsetClosureRequest R d) :
    AnyWidthPairClosureRequest R d := by
  rcases input with ⟨⟨⟨width, gadget⟩, offset⟩, hbound⟩
  change offset + 1 < width at hbound
  have hfirst : offset < width := by omega
  refine ⟨width,
    ⟨(gadget, (⟨offset, hfirst⟩, ⟨offset + 1, hbound⟩)), ?_⟩⟩
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

/-- Adjacent physical pair gluing, with the width and offset taken from
the input word. This definition does not assert planarity. -/
def AnyWidthOffsetClosureRequest.close
    (input : AnyWidthOffsetClosureRequest R d) :
    AnyWidthGadget R d :=
  input.toPairRequest.close

noncomputable def incrementUnary :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  addUnary.comp
    ((Program.identity unaryNatBitEncoding).fanout
      (constant unaryNatBitEncoding unaryNatBitEncoding 1))

@[simp] theorem incrementUnary_run (offset : ℕ) :
    incrementUnary.run offset = offset + 1 := by
  simp [incrementUnary]

noncomputable def rawPairRequestProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d × ℕ)
      (AnyWidthGadget R d × (ℕ × ℕ))
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        (prodBitEncoding natBitEncoding natBitEncoding)) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let getGadget := projectFirst gadgetEncoding unaryNatBitEncoding
  let getOffset := projectSecond gadgetEncoding unaryNatBitEncoding
  let firstIndex := unaryToBinary.comp getOffset
  let secondIndex := unaryToBinary.comp
    (incrementUnary.comp getOffset)
  exact getGadget.fanout (firstIndex.fanout secondIndex)

@[simp] theorem rawPairRequestProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) (offset : ℕ) :
    (rawPairRequestProgram signatureEncoding).run
      (gadget, offset) = (gadget, (offset, offset + 1)) := by
  simp [rawPairRequestProgram]

theorem toPairRequest_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthOffsetClosureRequest R d) :
    (anyWidthPairClosureRequestBitEncoding signatureEncoding).encode
        input.toPairRequest =
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        (prodBitEncoding natBitEncoding natBitEncoding)).encode
          (input.val.1, (input.val.2, input.val.2 + 1)) := by
  rcases input with ⟨⟨⟨width, gadget⟩, offset⟩, hbound⟩
  rfl

/-- The raw pair-index builder has exactly the bytes of the certified
any-width request on every valid input. -/
noncomputable def anyWidthOffsetPairRequestProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOffsetClosureRequest R d)
      (AnyWidthPairClosureRequest R d)
      (anyWidthOffsetClosureRequestBitEncoding signatureEncoding)
      (anyWidthPairClosureRequestBitEncoding signatureEncoding) where
  run := AnyWidthOffsetClosureRequest.toPairRequest
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := AnyWidthOffsetClosureRequest.toPairRequest)
      (raw := (rawPairRequestProgram signatureEncoding).outputSize)
    · intro input
      rfl
    · intro input
      rw [rawPairRequestProgram_run]
      exact (toPairRequest_encode signatureEncoding input).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := AnyWidthOffsetClosureRequest.toPairRequest)
      (raw := (rawPairRequestProgram signatureEncoding).polytime)
    · intro input
      rfl
    · intro input
      rw [rawPairRequestProgram_run]
      exact (toPairRequest_encode signatureEncoding input).symm

/-- One standard TM2 closes an input-selected adjacent boundary pair at
every input-selected width. The offset is charged in unary; the complete
vertex-label payload passes through the pair-glue machine. -/
noncomputable def anyWidthOffsetClosureProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOffsetClosureRequest R d)
      (AnyWidthGadget R d)
      (anyWidthOffsetClosureRequestBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  (anyWidthPairClosureProgramRawBacked signatureEncoding).comp
    (anyWidthOffsetPairRequestProgramRawBacked signatureEncoding)

/-- The offset closure program closes the input. -/
@[simp] theorem anyWidthOffsetClosureProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthOffsetClosureRequest R d) :
    (anyWidthOffsetClosureProgramRawBacked signatureEncoding).run
      input = input.close := rfl

end SymPlGH.Diagram.OrderedGadget
