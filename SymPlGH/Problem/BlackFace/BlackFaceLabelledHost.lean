module

public import SymPlGH.Problem.BlackFace.BlackFaceRawHost
public import SymPlGH.Diagram.CodeLabelledSelectedHostMachine

/-!
# The selected face host with literal label words

Labels are read from the original dart row at the least dart of each
host vertex. The fresh hub has an empty label word, which is excised
by the substitution. The selected host uses the standard raw encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Diagram SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

/-- A face host label word. -/
abbrev FaceHostWord := List Bool
/-- A selected face source with host words. -/
abbrev NumberedLabelledFace := SelectedFaceSource FaceHostWord
/-- The bit encoding of `NumberedLabelledFace`. -/
abbrev numberedLabelledFaceBits : BitEncoding NumberedLabelledFace := selectedFaceSourceBits bitstringEncoding

/-- A raw labelled face host: a shape with words and a selected vertex. -/
abbrev RawLabelledFaceHost := (RawShapeCode × List FaceHostWord) × ℕ
/-- The bit encoding of `RawLabelledFaceHost`. -/
abbrev rawLabelledFaceHostBits : BitEncoding RawLabelledFaceHost :=
  prodBitEncoding (prodBitEncoding RawShapeCode.bitEncoding (listBitEncoding bitstringEncoding)) natBitEncoding

abbrev N_blackFaceLabelledHost := natBitEncoding
abbrev Row_blackFaceLabelledHost := listBitEncoding N_blackFaceLabelledHost
abbrev BlackFaceLabelledHost.Words := listBitEncoding bitstringEncoding
open BlackFaceLabelledHost
private abbrev Tables := prodBitEncoding Row_blackFaceLabelledHost Row_blackFaceLabelledHost

def hostWordEntry : Program (List FaceHostWord × ℕ) FaceHostWord
    (prodBitEncoding Words N_blackFaceLabelledHost) bitstringEncoding :=
  (selectFramedListGetD bitstringEncoding []).comp (swapProduct Words N_blackFaceLabelledHost)

/-- Compile the raw shape, its original vertex payloads and the selected
hub address. The payloads are opaque to the geometry. -/
def selectedFaceLabelledHostProgram : Program NumberedLabelledFace RawLabelledFaceHost
    numberedLabelledFaceBits rawLabelledFaceHostBits := by
  let graph := projectFirst numberedFaceBitEncoding Words
  let labels := projectSecond numberedFaceBitEncoding Words
  let shape := selectedFaceRawHostProgram.comp graph
  let rotation := (projectFirst Row_blackFaceLabelledHost Row_blackFaceLabelledHost).comp (selectedFaceHubProgram.comp graph)
  let seeds := numericVertexRepresentatives.comp rotation
  let ordered := (retainedWordRow hostWordEntry).comp (labels.fanout seeds)
  let result := ((projectFirst RawShapeCode.bitEncoding N_blackFaceLabelledHost).comp shape).fanout ordered
  exact result.fanout ((projectSecond RawShapeCode.bitEncoding N_blackFaceLabelledHost).comp shape)

private theorem selectedFaceLabelledHostProgram_run (face : NumberedFace) (words : List FaceHostWord) :
    let selected := selectedFaceRawHostProgram.run face
    let seeds := numericVertexRepresentatives.run (selectedFaceHubProgram.run face).1
    selectedFaceLabelledHostProgram.run (face,words) =
      ((selected.1,seeds.map fun i => words[i]?.getD []),selected.2) := by
  simp only [selectedFaceLabelledHostProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    retainedWordRow_run,hostWordEntry,swapProduct_run,selectFramedListGetD_run]

namespace SelectedFaceCollar.OrderedHub

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}
variable {collar : SelectedFaceCollar code plane start} (hub : OrderedHub collar)

/-- The literal payload on each vertex of the ordered host. -/
def wordCode (words : List FaceHostWord) : LabelledCode (fun _ => FaceHostWord) where
  shape := hub.presentation.toShapeCode
  signatureCode := fun v =>
    let seeds := canonicalOrbitSeeds (hub.map.rotationPermutation hub.planar.1)
    let root := seeds.get (v.cast (List.length_map _))
    words[root.val]?.getD []

/-- The typed host selection used by oriented substitution. -/
def selectedWordCode (words : List FaceHostWord) : LabelledCode.SelectedVertexDependent (fun _ => FaceHostWord) :=
  ⟨hub.wordCode words,hub.presentation.toShapeCode_wellFormed hub.planar.1,hub.vertex⟩

/-- The raw host payload row is in the exact same order as the typed host labels. -/
theorem wordCode_labels (words : List FaceHostWord) :
    List.ofFn (hub.wordCode words).signatureCode =
      (canonicalOrbitSeeds (hub.map.rotationPermutation hub.planar.1)).map
        (fun root => words[root.val]?.getD []) := by
  let roots := canonicalOrbitSeeds (hub.map.rotationPermutation hub.planar.1)
  have size : (hub.wordCode words).shape.vertexCount = roots.length := List.length_map _
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map,size]
    rfl
  · intro i _ _
    simp only [List.getElem_ofFn,List.getElem_map]
    rfl

/-- The proof-erased numeric record is byte-for-byte the selected-host encoding. -/
theorem selectedWordCode_encode (words : List FaceHostWord) :
    rawLabelledFaceHostBits.encode
      ((RawShapeCode.ofShapeCode hub.presentation.toShapeCode,List.ofFn (hub.wordCode words).signatureCode),hub.vertex.val) =
      (LabelledCode.selectedVertexDependentBitEncoding (fun _ => bitstringEncoding)).encode (hub.selectedWordCode words) := by
  rfl

end SelectedFaceCollar.OrderedHub

/-- The decorated host printed from the numbered graph is a certified
selected insertion host, with the same actual ordered hub. -/
theorem selectedFaceLabelledHostProgram_exact (code : MapCode) (plane : code.IsPlane)
    (start : Fin code.dartCount) (words : List FaceHostWord) :
    ∃ collar : SelectedFaceCollar code plane start,
      ∃ hub : SelectedFaceCollar.OrderedHub collar,
        selectedFaceLabelledHostProgram.run (numberedFace code start,words) =
          ((RawShapeCode.ofShapeCode hub.presentation.toShapeCode,List.ofFn (hub.wordCode words).signatureCode),hub.vertex.val) := by
  obtain ⟨collar,hub,map,shape⟩ := selectedFaceRawHostProgram_exact code plane start
  refine ⟨collar,hub,?_⟩
  rw [selectedFaceLabelledHostProgram_run,map,shape]
  have read := numberedMapVertexSeeds_exact hub.map hub.planar.1
  change ((RawShapeCode.ofShapeCode hub.presentation.toShapeCode,
    (numericVertexRepresentatives.run (numericSuccessorTable hub.map.rotation)).map (fun i => words[i]?.getD [])),hub.vertex.val) = _
  rw [read,hub.wordCode_labels,List.map_map]
  rfl

end SymPlGH.Record
