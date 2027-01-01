module

public import SymPlGH.Diagram.CodeLabelledCorollaDependentMachine
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Complexity.Structured.Basic

/-!
# Fixed-arity typed corollas under raw-backed encoding

The dependent labelled-code machine prints the radial shape and copies one
encoded vertex signature. Its exact typed counterpart takes the signature in
the radial vertex's physical port order. The `OrderedGadget.corolla`
takes an external-order tensor and reverses its coordinates before storing
it; a second theorem assembles its machine from any proved program for that
coordinate reversal under the chosen signature encoding.

The arity is fixed in each program. No claim is made that a radial shape of
unbounded binary-specified arity can be printed in polynomial time in the
length of the arity numeral alone.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A radial corolla whose input is the signature stored at its sole
vertex, in physical port order. -/
def corollaFromVertexSignature (arity : ℕ)
    (signature : Signature R d arity) :
    OrderedGadget R d arity where
  shape := ShapeCode.corolla arity
  boundaryCount_eq := rfl
  wellFormed := ShapeCode.corolla_wellFormed arity
  signature := fun _ => signature

/-- The typed record has exactly the dependent labelled-code constructor's
shape and complete signature table. -/
theorem toLabelledCode_corollaFromVertexSignature
    (arity : ℕ) (signature : Signature R d arity) :
    (corollaFromVertexSignature arity signature).toLabelledCode =
      LabelledCode.corollaDependent arity signature := by
  rfl

/-- Fixed-arity standard polynomial-time TM2 for a typed corolla whose
supplied label is already in the radial vertex's physical order. -/
noncomputable def corollaFromVertexSignatureProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (arity : ℕ) :
    Program (Signature R d arity) (OrderedGadget R d arity)
      (signatureEncoding arity)
      (rawBackedBitEncoding signatureEncoding) where
  run := corollaFromVertexSignature arity
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := corollaFromVertexSignature arity)
      (raw :=
        (LabelledCode.corollaDependentProgramRawBacked
          signatureEncoding arity).outputSize)
    · intro _
      rfl
    · intro signature
      change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          (LabelledCode.corollaDependent arity signature) =
        (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          (corollaFromVertexSignature arity signature).toLabelledCode
      rw [toLabelledCode_corollaFromVertexSignature]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := corollaFromVertexSignature arity)
      (raw :=
        (LabelledCode.corollaDependentProgramRawBacked
          signatureEncoding arity).polytime)
    · intro _
      rfl
    · intro signature
      change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          (LabelledCode.corollaDependent arity signature) =
        (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
          (corollaFromVertexSignature arity signature).toLabelledCode
      rw [toLabelledCode_corollaFromVertexSignature]

end SymPlGH.Diagram.OrderedGadget
