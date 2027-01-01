module

public import SymPlGH.Problem.BlackFace.BlackFaceDecoratedProductProgram
public import SymPlGH.Problem.BlackFace.BlackFacePatchInsertion
public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue
public import SymPlGH.Diagram.CodeLabelledOrderedGadgetDependentBridge
/-!
# The decoded scalar of an addressed trace substitution

The selected host is closed. The exact local tensor equation thus
identifies the decoded scalar of the printed patch with that of the
actual prepared host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram

/-- Evaluate a closed labelled diagram using its supplied tensor tables. -/
def closedFaceCodeValue {K : Type} [CommSemiring K] {d : ℕ}
    (code : FacePatchCode) (well : code.shape.WellFormed) (closed : code.shape.boundaryCount = 0)
    (decode : (arity : ℕ) → FaceHostWord → Signature K d arity) : K :=
  (code.denote well decode).evaluate (fun port => Fin.elim0 (port.cast closed))

/-- The checked graft request of a numbered face graft. -/
abbrev selectedFaceGraftRequest (input : NumberedFaceGraftInput) :=
  (selectedFaceGraftComponents input).toChecked

/-- The selected face graft host is closed. -/
theorem selectedFaceGraftHost_closed (input : NumberedFaceGraftInput) :
    (selectedFaceGraftRequest input).host.shape.boundaryCount = 0 := by
  obtain ⟨base,plane,seed,source,_⟩ := input.val.1.property
  obtain ⟨collar,hub,hostRead⟩ := selectedFaceHostRequestProgram_exact input.val.1 base plane seed source
  have read := congrArg (fun host : FaceHostCode => host.code.shape.boundaryCount) hostRead
  exact read.trans rfl

/-- The closed scalar of the collared host including its selected trace. -/
def selectedFaceGraftHostValue {K : Type} [CommSemiring K] {d : ℕ}
    (input : NumberedFaceGraftInput) (decode : (arity : ℕ) → FaceHostWord → Signature K d arity) : K :=
  let request := selectedFaceGraftRequest input
  closedFaceCodeValue request.host request.hostWellFormed (selectedFaceGraftHost_closed input) decode

/-- The supplied tables realize the removed tensor at its exact oriented slots. -/
def SelectedTraceRealized {K : Type} [CommSemiring K] {d : ℕ}
    (input : NumberedFaceGraftInput) (decode : (arity : ℕ) → FaceHostWord → Signature K d arity) : Prop :=
  let request := selectedFaceGraftRequest input
  let patch := LabelledCode.decodedInsertionGadgetDependent request decode
  ∀ values : Fin (request.host.shape.arity request.removed) → Domain d,
    patch.evaluate (values ∘ Fin.revPerm) =
      decode _ (request.host.signatureCode request.removed) values

end SymPlGH.Record
