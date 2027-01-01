module

public import SymPlGH.Diagram.OrderedGadget
public import SymPlGH.Diagram.CodeLabelledDisjointUnionDependentMachine

/-!
# Raw-backed bit machine for ordered gadget juxtaposition

The typed boundary count and well-formedness proof have no serialized
payload. A gadget therefore uses the same bytes as its dependent labelled
code. The dependent disjoint-union machine computes juxtaposition
because their complete shape and signature tables agree exactly.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Forget only the external count and well-formedness proofs. -/
def toLabelledCode {n : ℕ} (gadget : OrderedGadget R d n) :
    LabelledCode (Signature R d) where
  shape := gadget.shape
  signatureCode := gadget.signature

/-- At fixed boundary width, the labelled code retains every data field of
the typed gadget. The omitted fields are propositions. -/
theorem toLabelledCode_injective {n : ℕ} :
    Function.Injective
      (toLabelledCode : OrderedGadget R d n → LabelledCode (Signature R d)) := by
  intro first second hcode
  cases first with
  | mk firstShape firstBoundary firstWell firstSignature =>
    cases second with
    | mk secondShape secondBoundary secondWell secondSignature =>
      cases hcode
      rfl

/-- Raw-backed encoding of the full typed open gadget. -/
noncomputable def rawBackedBitEncoding {n : ℕ}
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (OrderedGadget R d n) := by
  classical
  let codeEncoding := LabelledCode.rawBackedBitEncoding signatureEncoding
  exact {
    encode := fun gadget => codeEncoding.encode gadget.toLabelledCode
    decode := fun bits => do
      let code ← codeEncoding.decode bits
      if hboundary : code.shape.boundaryCount = n then
        if hwell : code.shape.WellFormed then
          some ⟨code.shape, hboundary, hwell, code.signatureCode⟩
        else none
      else none
    decode_encode := by
      intro gadget
      rcases gadget with ⟨shape, hboundary, hwell, signature⟩
      simp [toLabelledCode, hboundary, hwell, codeEncoding]
  }

/-- The raw-backed encoding of an ordered gadget encodes its raw shape together with its vertex
    signatures. -/
@[simp] theorem rawBackedBitEncoding_encode {n : ℕ}
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : OrderedGadget R d n) :
    (rawBackedBitEncoding signatureEncoding).encode gadget =
      (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
        gadget.toLabelledCode := rfl

private theorem castArity_eq_cast
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (signature : Signature R d sourceArity) :
    Tensor.castArity harity signature =
      cast (congrArg (Signature R d) harity.symm) signature := by
  cases harity
  rfl

/-- The generic dependent code union is the exact code of juxtaposition. -/
theorem toLabelledCode_juxtapose {m n : ℕ}
    (first : OrderedGadget R d m)
    (second : OrderedGadget R d n) :
    (first.juxtapose second).toLabelledCode =
      LabelledCode.disjointUnionDependent first.toLabelledCode
        second.toLabelledCode := by
  unfold toLabelledCode OrderedGadget.juxtapose
    LabelledCode.disjointUnionDependent
  simp only [LabelledCode.mk.injEq]
  constructor
  · trivial
  · apply heq_of_eq
    funext vertex
    refine Fin.addCases ?_ ?_ vertex
    · intro left
      simp [ShapeCode.disjointUnionSignature, castArity_eq_cast]
    · intro right
      simp [ShapeCode.disjointUnionSignature, castArity_eq_cast]

/-- Juxtaposition uses the dependent labelled-code TM2 on exactly
the same input and output bytes. -/
noncomputable def juxtaposeProgramRawBacked {m n : ℕ}
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      (OrderedGadget R d m × OrderedGadget R d n)
      (OrderedGadget R d (m + n))
      (prodBitEncoding (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding))
      (rawBackedBitEncoding signatureEncoding) where
  run input := input.1.juxtapose input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        OrderedGadget R d m × OrderedGadget R d n =>
          (input.1.toLabelledCode, input.2.toLabelledCode))
      (function := fun input :
        OrderedGadget R d m × OrderedGadget R d n =>
          input.1.juxtapose input.2)
      (raw := (LabelledCode.disjointUnionDependentProgramRawBacked
        signatureEncoding).outputSize)
    · intro input
      rfl
    · intro input
      change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
        (LabelledCode.disjointUnionDependent
          input.1.toLabelledCode input.2.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          ((input.1.juxtapose input.2).toLabelledCode)
      rw [toLabelledCode_juxtapose]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        OrderedGadget R d m × OrderedGadget R d n =>
          (input.1.toLabelledCode, input.2.toLabelledCode))
      (function := fun input :
        OrderedGadget R d m × OrderedGadget R d n =>
          input.1.juxtapose input.2)
      (raw := (LabelledCode.disjointUnionDependentProgramRawBacked
        signatureEncoding).polytime)
    · intro input
      rfl
    · intro input
      change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
        (LabelledCode.disjointUnionDependent
          input.1.toLabelledCode input.2.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          ((input.1.juxtapose input.2).toLabelledCode)
      rw [toLabelledCode_juxtapose]

end SymPlGH.Diagram.OrderedGadget
