module

public import SymPlGH.Diagram.CodeLabelledBoundaryRotateDependentSize
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.OrderedGadgetRotation

/-!
# Encoded-output size of typed gadget rotation

The typed gadget operation has exactly the dependent labelled-code rotation
as its output. Every vertex label stays in place, so the cubic raw-backed
size certificate transports directly to the typed encoding. The
standard-machine certificate is in `OrderedGadgetRotationMachine`.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity

variable {R : Type} {d : ℕ}

/-- Typed cyclic rotation has exactly the corresponding dependent
labelled-code output. -/
theorem toLabelledCode_rotateExternal {n : ℕ}
    (gadget : OrderedGadget R d n) :
    gadget.rotateExternal.toLabelledCode =
      LabelledCode.rotateBoundaryDependent gadget.toLabelledCode := by
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  rfl

/-- Cubic encoded-output bound for one external-port rotation, uniform in
the arity-dependent signature encoders. -/
theorem rotateExternal_polynomialOutputSize_rawBacked {n : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    PolynomialOutputSize
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding)
      (rotateExternal (n := n)) := by
  apply PolynomialOutputSize.transport_encoding
    (inputMap := toLabelledCode)
    (function := rotateExternal)
    (raw :=
      LabelledCode.rotateBoundaryDependent_polynomialOutputSize_rawBacked
        signatureEncoding)
  · intro gadget
    rfl
  · intro gadget
    change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
        (LabelledCode.rotateBoundaryDependent gadget.toLabelledCode) =
      (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
        gadget.rotateExternal.toLabelledCode
    rw [toLabelledCode_rotateExternal]

end SymPlGH.Diagram.OrderedGadget
