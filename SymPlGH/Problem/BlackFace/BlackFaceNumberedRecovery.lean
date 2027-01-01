module

public import SymPlGH.Problem.BlackFace.BlackFaceGraftProgram
public import SymPlGH.Source.RawShapeCanonicalRotationTableProgram

/-!
# Recovering numbered tables after a closed face graft

The attachment row pays for one lookup per dart. Each lookup copies
the label of the attached vertex without interpreting its payload.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian

abbrev N_blackFaceNumberedRecovery := natBitEncoding
private abbrev Row := listBitEncoding N_blackFaceNumberedRecovery
abbrev BlackFaceNumberedRecovery.Words := listBitEncoding bitstringEncoding
open BlackFaceNumberedRecovery
abbrev BlackFaceNumberedRecovery.Raw := RawShapeCode.bitEncoding
abbrev RawRecord := prodBitEncoding Raw Words

def rawFacePatch (code : FacePatchCode) : RawShapeCode × List FaceHostWord :=
  (RawShapeCode.ofShapeCode code.shape,List.ofFn code.signatureCode)

def rawFacePatchProgram : Program FacePatchCode
    (RawShapeCode × List FaceHostWord) facePatchCodeBits RawRecord where
  run := rawFacePatch
  outputSize := PolynomialOutputSize.transport_encoding rawFacePatch rawFacePatch
    (fun _ => rfl) (fun _ => rfl) (Program.identity RawRecord).outputSize
  polytime := PolytimeComputable.transport_encoding rawFacePatch rawFacePatch
    (fun _ => rfl) (fun _ => rfl) (Program.identity RawRecord).polytime

def dartWordProgram :
    Program (List FaceHostWord × ℕ) FaceHostWord (prodBitEncoding Words N_blackFaceNumberedRecovery) bitstringEncoding := by
  let words := projectFirst Words N_blackFaceNumberedRecovery
  let attachment := projectSecond Words N_blackFaceNumberedRecovery
  exact (selectFramedListGetD bitstringEncoding []).comp ((divTwo.comp attachment).fanout words)

private theorem dartWordProgram_run (words : List FaceHostWord) (attachment : ℕ) :
    dartWordProgram.run (words,attachment) = words[attachment/2]?.getD [] := by
  simp [dartWordProgram]

/-- Read the literal canonical rotation, pairing, requested start
address and payload row of a closed raw-backed labelled diagram. -/
def numberedFaceRecoveryProgram : Program (FacePatchCode × ℕ) NumberedLabelledFace
    (prodBitEncoding facePatchCodeBits N_blackFaceNumberedRecovery) numberedLabelledFaceBits := by
  let input := rawFacePatchProgram.parallel (Program.identity N_blackFaceNumberedRecovery)
  let record := projectFirst RawRecord N_blackFaceNumberedRecovery
  let shape := (projectFirst Raw Words).comp record
  let words := (projectSecond Raw Words).comp record
  let attachment := (RawShapeCode.fixedNaturalRowProgram 4).comp shape
  let pairing := (RawShapeCode.fixedNaturalRowProgram 5).comp shape
  let rotation := rawClosedRotationTableProgram.comp shape
  let start := projectSecond RawRecord N_blackFaceNumberedRecovery
  let labels := (retainedWordRow dartWordProgram).comp (words.fanout attachment)
  exact (((rotation.fanout pairing).fanout start).fanout labels).comp input

/-- Actual payload of a dart incident with an internal vertex. -/
def facePatchDartWord (code : FacePatchCode) (dart : Fin code.shape.flag_count) : FaceHostWord :=
  (code.shape.attach dart).elim code.signatureCode (fun _ => [])

private theorem dartWord_ofShapeCode (code : FacePatchCode) (closed : code.shape.boundaryCount = 0) :
    (RawShapeCode.ofShapeCode code.shape).attach.map
      (fun a => (List.ofFn code.signatureCode)[a/2]?.getD []) =
      List.ofFn (facePatchDartWord code) := by
  simp only [RawShapeCode.ofShapeCode,List.map_ofFn,List.ofFn_inj]
  funext dart
  cases h : code.shape.attach dart with
  | inl vertex =>
    simp [facePatchDartWord,h,RawShapeCode.attachmentCode,vertex.isLt]
  | inr b =>
    exact Fin.elim0 (b.cast closed)

/-- Reading a fresh address after a graft does not renumber its
canonical physical dart. The emitted payload row is in dart order. -/
theorem numberedFaceRecoveryProgram_exact (code : FacePatchCode)
    (well : code.shape.WellFormed) (closed : code.shape.boundaryCount = 0)
    (start : Fin code.shape.flag_count) :
    numberedFaceRecoveryProgram.run (code,start.val) =
      (numberedFace (canonicalMap code.shape well) start,List.ofFn (facePatchDartWord code)) := by
  simp only [numberedFaceRecoveryProgram,Program.comp_run,Program.fanout_run,Program.parallel_run,
    Program.identity_run,rawFacePatchProgram,rawFacePatch,projectFirst_run,projectSecond_run,
    RawShapeCode.fixedNaturalRowProgram_run,rawClosedRotationTableProgram_run,
    retainedWordRow_run,dartWordProgram_run]
  change (((rawClosedRotationTable (RawShapeCode.ofShapeCode code.shape),
    (RawShapeCode.ofShapeCode code.shape).pairing),start.val),
    (RawShapeCode.ofShapeCode code.shape).attach.map (fun a => (List.ofFn code.signatureCode)[a/2]?.getD [])) = _
  rw [rawClosedRotationTable_ofShapeCode code.shape well closed, dartWord_ofShapeCode code closed]
  simp only [numberedFace,markerMapNumericTables,RawShapeCode.ofShapeCode,List.map_ofFn]
  rfl

end SymPlGH.Record
