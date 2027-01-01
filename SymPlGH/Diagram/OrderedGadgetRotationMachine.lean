module

public import SymPlGH.Diagram.CodeLabelledBoundaryRotateDependentMachine
public import SymPlGH.Diagram.OrderedGadgetRotationSize

/-!
# Standard-machine cyclic rotation of typed external ports

The typed gadget's labelled code after rotation is exactly the dependent
labelled-code machine output. The raw-backed gadget encoding is literally
that labelled-code encoding, so the machine and size certificate transport
without changing any input or output bit.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Standard polynomial-time TM2 for one cyclic rotation of a typed
gadget's external boundary, with its cubic encoded-output bound. -/
noncomputable def rotateExternalProgramRawBacked {n : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (OrderedGadget R d n) (OrderedGadget R d n)
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := rotateExternal
  outputSize :=
    rotateExternal_polynomialOutputSize_rawBacked
      signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := toLabelledCode)
      (function := rotateExternal)
      (raw :=
        (LabelledCode.rotateBoundaryDependentProgramRawBacked
          signatureEncoding).polytime)
    · intro gadget
      rfl
    · intro gadget
      change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          (LabelledCode.rotateBoundaryDependent gadget.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          gadget.rotateExternal.toLabelledCode
      rw [toLabelledCode_rotateExternal]

end SymPlGH.Diagram.OrderedGadget
