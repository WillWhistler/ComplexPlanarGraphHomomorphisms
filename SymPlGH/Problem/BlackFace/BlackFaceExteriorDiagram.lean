module

public import SymPlGH.Problem.BlackFace.BlackFaceClosedValue
public import SymPlGH.Diagram.OrderedGadgetInsertionDenotation
/-!
# The actual excised host and its numbered exposed cut

The literal half-edge diagram is read using the surviving labels
of the selected host. Its ordered boundary is exactly the
removed hub's ports, because the selected host was closed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram

variable {K : Type} [CommSemiring K] {d : ℕ}
variable (input : NumberedFaceGraftInput)
variable (decode : (arity : ℕ) → FaceHostWord → Signature K d arity)

/-- The literal surviving half-edge diagram, with the old boundary
followed by the selected ordered ports. -/
def selectedFaceExteriorDiagram :
    let request := selectedFaceGraftRequest input
    HalfEdge K d (Fin (request.host.shape.boundaryCount + request.host.shape.arity request.removed)) :=
  let request := selectedFaceGraftRequest input
  (request.host.shape.exciseVertex request.hostWellFormed request.removed).denote
    (request.host.shape.exciseVertex_wellFormed request.hostWellFormed request.removed)
    (ShapeCode.exciseVertexSignature request.host.shape request.hostWellFormed
      (fun v => decode _ (request.host.signatureCode v)) request.removed)

variable {n : ℕ}
variable (width : n = (selectedFaceGraftRequest input).host.shape.arity (selectedFaceGraftRequest input).removed)

end SymPlGH.Record
