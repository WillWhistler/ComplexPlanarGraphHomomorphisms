module

public import SymPlGH.Problem.BlackFace.BlackFaceProductPatchProgram
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Compiling the decorated graph of a selected black face

The tour contributes one product control per noninitial occurrence.
The resulting reflected patch is substituted at the numbered hub.
The source contains the original tables and the original label words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Source

abbrev BlackFaceDecoratedProductProgram.Controls := listBitEncoding unitBitEncoding
open BlackFaceDecoratedProductProgram
abbrev BlackFaceDecoratedProductProgram.Words := listBitEncoding bitstringEncoding
abbrev N_blackFaceDecoratedProductProgram := natBitEncoding
private abbrev Row := listBitEncoding N_blackFaceDecoratedProductProgram

/-- The noninitial face-walk frames pay for precisely the binary joins. -/
def faceProductControlsProgram : Program CertifiedNumberedLabelledFace (List Unit)
    certifiedNumberedLabelledFaceBits Controls :=
  ((mapFramedList (constant N_blackFaceDecoratedProductProgram unitBitEncoding ())).comp ((dropFirstFramedList N_blackFaceDecoratedProductProgram).comp
    (selectedFaceDartTourProgram.comp (projectFirst numberedFaceBitEncoding Words)))).restrictInput

/-- There is one face product control fewer than darts in the selected face tour. -/
theorem faceProductControlsProgram_length (input : CertifiedNumberedLabelledFace) :
    (faceProductControlsProgram.run input).length = (selectedFaceDartTourProgram.run input.val.1).length - 1 := by
  simp only [faceProductControlsProgram,Program.restrictInput_run,Program.comp_run,projectFirst_run,
    mapFramedList_run,dropFirstFramedList_run,List.length_map,List.length_drop]

/-- The dart tour of a selected face is nonempty. -/
theorem numberedFaceDartTour_nonempty (input : CertifiedNumberedLabelledFace) :
    0 < (selectedFaceDartTourProgram.run input.val.1).length := by
  obtain ⟨code,plane,start,read,_⟩ := input.property
  rw [read,selectedFaceDartTourProgram_exact code plane start,List.length_map]
  exact MapCode.orbitPortList_nonempty _ _

variable {K : Type} {d : ℕ}
variable (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)
variable (product_word traceWord : FaceHostWord)

/-- The actual selected host with its compatible generated comb patch. -/
def decoratedFaceProductGraftInput (input : CertifiedNumberedLabelledFace) : NumberedFaceGraftInput := by
  let n := (faceProductControlsProgram.run input).length
  let patch := labelledFaceProductPatch product trace product_word traceWord n
  refine ⟨(input,patch),labelledFaceProductPatch_wellFormed ..,?_⟩
  have length : n+1 = (selectedFaceDartTourProgram.run input.val.1).length := by
    dsimp only [n]
    rw [faceProductControlsProgram_length, Nat.sub_add_cancel (numberedFaceDartTour_nonempty input)]
  exact (labelledFaceProductPatch_boundaryCount ..).trans length

def decoratedFaceProductGraftInputProgram :
    Program CertifiedNumberedLabelledFace NumberedFaceGraftInput
      certifiedNumberedLabelledFaceBits numberedFaceGraftBits := by
  let raw := (Program.identity certifiedNumberedLabelledFaceBits).fanout
    ((faceProductPatchProgram product trace product_word traceWord).comp faceProductControlsProgram)
  let f := decoratedFaceProductGraftInput product trace product_word traceWord
  have bytes : ∀ input, (prodBitEncoding certifiedNumberedLabelledFaceBits facePatchCodeBits).encode (raw.run input) =
      numberedFaceGraftBits.encode (f input) := fun _ => rfl
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding id f (fun _ => rfl) bytes raw.outputSize
    polytime := PolytimeComputable.transport_encoding id f (fun _ => rfl) bytes raw.polytime }

/-- A source-paid machine for the complete numbered, labelled
selected-face replacement. The patch and its labels are synthesized. -/
def decoratedFaceProductProgram : Program CertifiedNumberedLabelledFace FacePatchCode
    certifiedNumberedLabelledFaceBits facePatchCodeBits :=
  selectedFaceGraftProgram.comp (decoratedFaceProductGraftInputProgram product trace product_word traceWord)

/-- The decorated face product program runs the selected face graft program on the decorated
    product graft input of the face. -/
@[simp] theorem decoratedFaceProductProgram_run (input : CertifiedNumberedLabelledFace) :
    (decoratedFaceProductProgram product trace product_word traceWord).run input =
      selectedFaceGraftProgram.run (decoratedFaceProductGraftInput product trace product_word traceWord input) := rfl

end SymPlGH.Record
