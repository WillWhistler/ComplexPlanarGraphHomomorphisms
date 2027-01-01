module

public import SymPlGH.Problem.BlackFace.BlackFaceLabelledHost
public import SymPlGH.Encoding.Subtype

/-!
# Certifying the numbered labelled host word

The erased input proof identifies the two numeric rows with a plane
map and the payload row with its original darts. The writer's bytes
are the typed selected-vertex encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Proof field for a genuine selected face and its original payload row. -/
def NumberedLabelledFaceValid (input : NumberedLabelledFace) : Prop :=
  ∃ (code : MapCode) (_ : code.IsPlane) (start : Fin code.dartCount),
    input.1 = numberedFace code start ∧ input.2.length = code.dartCount

/-- Certified numbered labelled faces. -/
abbrev CertifiedNumberedLabelledFace := { input : NumberedLabelledFace // NumberedLabelledFaceValid input }

/-- The bit encoding of `CertifiedNumberedLabelledFace`. -/
def certifiedNumberedLabelledFaceBits : BitEncoding CertifiedNumberedLabelledFace := by
  classical
  exact BitEncoding.restrict numberedLabelledFaceBits NumberedLabelledFaceValid

/-- Labelled host codes with a selected vertex. -/
abbrev FaceHostCode := LabelledCode.SelectedVertexDependent (fun _ => FaceHostWord)
/-- The bit encoding of `FaceHostCode`. -/
abbrev faceHostCodeBits : BitEncoding FaceHostCode :=
  LabelledCode.selectedVertexDependentBitEncoding (fun _ => bitstringEncoding)

/-- The typed selected host has the exact printed word and face-tour arity. -/
theorem exists_faceHostCode (input : CertifiedNumberedLabelledFace) :
    ∃ host : FaceHostCode,
      rawLabelledFaceHostBits.encode (selectedFaceLabelledHostProgram.run input.val) = faceHostCodeBits.encode host ∧
      host.code.shape.arity host.vertex = (selectedFaceDartTourProgram.run input.val.1).length := by
  obtain ⟨code,plane,start,realized,_⟩ := input.property
  obtain ⟨collar,hub,read⟩ := selectedFaceLabelledHostProgram_exact code plane start input.val.2
  refine ⟨hub.selectedWordCode input.val.2,?_,?_⟩
  · have same : input.val = (numberedFace code start,input.val.2) := Prod.ext realized rfl
    rw [same,read]
    exact hub.selectedWordCode_encode input.val.2
  · rw [realized,selectedFaceDartTourProgram_exact code plane start,List.length_map]
    exact hub.arity

/-- The numbered host program exposed through the checked
selected-vertex type. The bitstrings contain no proof data. -/
def selectedFaceHostRequestProgram : Program CertifiedNumberedLabelledFace FaceHostCode
    certifiedNumberedLabelledFaceBits faceHostCodeBits where
  run input := Classical.choose (exists_faceHostCode input)
  outputSize := PolynomialOutputSize.transport_encoding (inputMap := Subtype.val)
    (function := fun input => Classical.choose (exists_faceHostCode input)) (fun _ => rfl)
    (fun input => (Classical.choose_spec (exists_faceHostCode input)).1)
    selectedFaceLabelledHostProgram.outputSize
  polytime := PolytimeComputable.transport_encoding (inputMap := Subtype.val)
    (function := fun input => Classical.choose (exists_faceHostCode input)) (fun _ => rfl)
    (fun input => (Classical.choose_spec (exists_faceHostCode input)).1)
    selectedFaceLabelledHostProgram.polytime

/-- On every certified source the host arity is the literal tour length. -/
theorem selectedFaceHostRequestProgram_arity (input : CertifiedNumberedLabelledFace) :
    let host := selectedFaceHostRequestProgram.run input
    host.code.shape.arity host.vertex = (selectedFaceDartTourProgram.run input.val.1).length :=
  (Classical.choose_spec (exists_faceHostCode input)).2

/-- The host request program certifies the numbered labelled host word of the selected face. -/
theorem selectedFaceHostRequestProgram_exact (input : CertifiedNumberedLabelledFace)
    (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount)
    (realized : input.val.1 = numberedFace code start) :
    ∃ collar : SelectedFaceCollar code plane start,
      ∃ hub : SelectedFaceCollar.OrderedHub collar,
        selectedFaceHostRequestProgram.run input = hub.selectedWordCode input.val.2 := by
  obtain ⟨collar,hub,read⟩ := selectedFaceLabelledHostProgram_exact code plane start input.val.2
  refine ⟨collar,hub,?_⟩
  apply faceHostCodeBits.encode_injective
  have exactEncoding := (Classical.choose_spec (exists_faceHostCode input)).1
  change rawLabelledFaceHostBits.encode (selectedFaceLabelledHostProgram.run input.val) =
    faceHostCodeBits.encode (selectedFaceHostRequestProgram.run input) at exactEncoding
  have same : input.val = (numberedFace code start,input.val.2) := Prod.ext realized rfl
  rw [← exactEncoding,same,read]
  exact hub.selectedWordCode_encode input.val.2

end SymPlGH.Record
