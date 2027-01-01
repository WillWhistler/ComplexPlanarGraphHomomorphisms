module

public import SymPlGH.Problem.BlackFace.BlackFaceScheduleCap
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedPayload
public import SymPlGH.Problem.BlackFace.BlackFaceClosedValue

/-!
# Scalar preservation along the simultaneous face writer

Each addressed step compares its prepared host with the current
marked layout and its oriented replacement with the removed trace.
These two equations identify the value of the actual polynomial-time
output after all selected faces have been processed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source

variable {K : Type} [CommSemiring K] {d : ℕ}

/-- The scalar of a checked closed layout with the supplied decoder. -/
def ClosedFaceLayout.value (layout : ClosedFaceLayout)
    (decode : (arity : ℕ) → FaceHostWord → Signature K d arity) : K :=
  closedFaceCodeValue layout.val layout.wellFormed layout.closed decode

variable (product : Signature K d 3) (trace : Signature K d 1)
variable (product_word traceWord : FaceHostWord)
variable (decode : (arity : ℕ) → FaceHostWord → Signature K d arity)

/-- The collar's decoded marked tensors have the old scalar, and
the two printed coupon tables realize the selected ordered trace. -/
structure NumberedFaceStepEquations (request : FaceGraftAddress) : Prop where
  source :
    selectedFaceGraftHostValue (numberedFaceGraftInput product trace product_word traceWord request) decode =
      request.val.1.value decode
  traceTable :
    SelectedTraceRealized (numberedFaceGraftInput product trace product_word traceWord request) decode

end SymPlGH.Record
