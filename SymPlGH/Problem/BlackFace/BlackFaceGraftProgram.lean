module

public import SymPlGH.Problem.BlackFace.BlackFaceHostRequest
public import SymPlGH.Diagram.CodeLabelledInsertionAssemblerMachine
public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentMachine
public import SymPlGH.Diagram.CodeGlueFoldSize
public import SymPlGH.Diagram.CodeWellFormedCounts
/-!
# Costed labelled patch insertion at a numbered face

The host comes from the original numeric rotation map and the opaque
payload row. The second word is a well-formed ordered patch with the
same width as the face. The general selected substitution writer keeps
each surviving label and consumes exactly that interface.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Labelled codes with face host words. -/
abbrev FacePatchCode := LabelledCode (fun _ => FaceHostWord)
/-- The bit encoding of `FacePatchCode`. -/
abbrev facePatchCodeBits : BitEncoding FacePatchCode := LabelledCode.rawBackedBitEncoding (fun _ => bitstringEncoding)

/-- A numbered face graft input: a certified face and a patch. -/
abbrev NumberedFaceGraftInput :=
  { source : CertifiedNumberedLabelledFace × FacePatchCode //
    source.2.shape.WellFormed ∧
      source.2.shape.boundaryCount = (selectedFaceDartTourProgram.run source.1.val.1).length }

/-- The bit encoding of `NumberedFaceGraftInput`. -/
def numberedFaceGraftBits : BitEncoding NumberedFaceGraftInput := by
  classical
  exact BitEncoding.restrict (prodBitEncoding certifiedNumberedLabelledFaceBits facePatchCodeBits) _

abbrev BlackFaceGraftProgram.Components := LabelledCode.SelectedInsertionComponents (fun _ => FaceHostWord)
open BlackFaceGraftProgram
abbrev ComponentsBits : BitEncoding Components :=
  LabelledCode.selectedInsertionComponentsBitEncoding (fun _ => bitstringEncoding)

/-- The chosen host shape and the patch expose the one precise common port count. -/
def selectedFaceGraftComponents (input : NumberedFaceGraftInput) : Components :=
  ⟨(selectedFaceHostRequestProgram.run input.val.1,input.val.2),input.property.1,
    input.property.2.trans (selectedFaceHostRequestProgram_arity input.val.1).symm⟩

abbrev ComponentSourceBits := prodBitEncoding certifiedNumberedLabelledFaceBits facePatchCodeBits
abbrev ComponentTargetBits := prodBitEncoding faceHostCodeBits facePatchCodeBits

def rawComponentsProgram :
    Program (CertifiedNumberedLabelledFace × FacePatchCode) (FaceHostCode × FacePatchCode)
      ComponentSourceBits ComponentTargetBits :=
  selectedFaceHostRequestProgram.parallel (Program.identity facePatchCodeBits)

theorem source_encode (input : NumberedFaceGraftInput) :
    ComponentSourceBits.encode input.val = numberedFaceGraftBits.encode input := rfl

theorem components_encode (input : NumberedFaceGraftInput) :
    ComponentTargetBits.encode (rawComponentsProgram.run input.val) =
      ComponentsBits.encode (selectedFaceGraftComponents input) := rfl

def selectedFaceGraftComponentsProgram :
    Program NumberedFaceGraftInput Components numberedFaceGraftBits ComponentsBits where
  run := selectedFaceGraftComponents
  outputSize := PolynomialOutputSize.transport_encoding Subtype.val selectedFaceGraftComponents
    source_encode components_encode rawComponentsProgram.outputSize
  polytime := PolytimeComputable.transport_encoding Subtype.val selectedFaceGraftComponents
    source_encode components_encode rawComponentsProgram.polytime

/-- Emit a standard raw-backed labelled shape after the actual face insertion. -/
def selectedFaceGraftProgram : Program NumberedFaceGraftInput FacePatchCode numberedFaceGraftBits facePatchCodeBits :=
  (LabelledCode.insertFromSelectedComponentsProgramRawBacked (fun _ => bitstringEncoding)).comp
    selectedFaceGraftComponentsProgram

/-- The selected face graft program inserts the checked graft components of the input as an
    oriented dependent code. -/
@[simp] theorem selectedFaceGraftProgram_run (input : NumberedFaceGraftInput) :
    selectedFaceGraftProgram.run input =
      LabelledCode.insertOrientedDependent (selectedFaceGraftComponents input).toChecked := rfl

end SymPlGH.Record
