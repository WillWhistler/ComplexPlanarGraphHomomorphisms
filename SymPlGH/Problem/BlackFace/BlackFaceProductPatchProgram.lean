module

public import SymPlGH.Problem.BlackFace.BlackFaceRawPatchProgram
public import SymPlGH.Problem.BlackFace.BlackFaceRawReflection
public import SymPlGH.Problem.BlackFace.BlackFaceGraftProgram

/-!
# Labelled product patch in the oriented input convention

The reflected patch starts with the trace label and then has one
product label per binary join. Labels are opaque bitstrings. The
geometry does not inspect the matrix presentation or label payloads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev BlackFaceProductPatchProgram.Controls := listBitEncoding unitBitEncoding
open BlackFaceProductPatchProgram
abbrev BlackFaceProductPatchProgram.Raw := RawShapeCode.bitEncoding
abbrev BlackFaceProductPatchProgram.Words := listBitEncoding bitstringEncoding

variable {K : Type} {d : ℕ}
variable (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)

/-- The checked reflected patch with the two supplied opaque coupon labels. -/
def labelledFaceProductPatch (product_word traceWord : FaceHostWord) (n : ℕ) : FacePatchCode where
  shape := (reflectFacePatch (blackFaceClosedHostPatch product trace n)).shape
  signatureCode := fun vertex => if vertex.val = 0 then traceWord else product_word

/-- The labelled face product patch with parameter `n` has `n + 1` boundary ports. -/
@[simp] theorem labelledFaceProductPatch_boundaryCount (product_word traceWord : FaceHostWord) (n : ℕ) :
    (labelledFaceProductPatch product trace product_word traceWord n).shape.boundaryCount = n+1 :=
  (blackFaceClosedHostPatch product trace n).boundaryCount_eq

/-- A product patch with `n` steps has `n + 1` vertices. -/
@[simp] theorem labelledFaceProductPatch_vertexCount (product_word traceWord : FaceHostWord) (n : ℕ) :
    (labelledFaceProductPatch product trace product_word traceWord n).shape.vertexCount = n+1 :=
  blackFaceClosedHostPatch_couponCount product trace n

/-- The labelled face product patch is well formed. -/
theorem labelledFaceProductPatch_wellFormed (product_word traceWord : FaceHostWord) (n : ℕ) :
    (labelledFaceProductPatch product trace product_word traceWord n).shape.WellFormed :=
  (reflectFacePatch (blackFaceClosedHostPatch product trace n)).wellFormed

/-- Exact vertex label order in the reflected product patch. -/
theorem labelledFaceProductPatch_words (product_word traceWord : FaceHostWord) (n : ℕ) :
    List.ofFn (labelledFaceProductPatch product trace product_word traceWord n).signatureCode =
      traceWord :: List.replicate n product_word := by
  let patch := labelledFaceProductPatch product trace product_word traceWord n
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_cons,List.length_replicate,labelledFaceProductPatch_vertexCount]
  · intro i _ _
    cases i with
    | zero => simp [labelledFaceProductPatch]
    | succ i => simp [labelledFaceProductPatch]

/-- Print the reflected raw shape and the literal coupon label row. -/
def rawFaceProductPatchProgram (product_word traceWord : FaceHostWord) :
    Program (List Unit) (RawShapeCode × List FaceHostWord) Controls (prodBitEncoding Raw Words) := by
  let shape := reflectRawShapeProgram.comp (blackFaceRawClosedPatchProgram product trace)
  let names := (appendFramedList bitstringEncoding).comp
    ((constant Controls Words [traceWord]).fanout (mapFramedList (constant unitBitEncoding bitstringEncoding product_word)))
  exact shape.fanout names

/-- The raw product patch program prints the raw shape code of the labelled product patch with one
    step per input entry. -/
theorem rawFaceProductPatchProgram_exact (product_word traceWord : FaceHostWord) (steps : List Unit) :
    (rawFaceProductPatchProgram product trace product_word traceWord).run steps =
      (RawShapeCode.ofShapeCode (labelledFaceProductPatch product trace product_word traceWord steps.length).shape,
        List.ofFn (labelledFaceProductPatch product trace product_word traceWord steps.length).signatureCode) := by
  have constantLabel : (constant unitBitEncoding bitstringEncoding product_word).run =
      (fun _ : Unit => product_word) := rfl
  simp only [rawFaceProductPatchProgram,Program.comp_run,Program.fanout_run,blackFaceRawClosedPatchProgram_exact,
    reflectRawShapeProgram_exact,appendFramedList_run,constant_run,mapFramedList_run,constantLabel,List.map_const',
    labelledFaceProductPatch_words,List.singleton_append]
  rfl

theorem rawFaceProductPatchProgram_bytes (product_word traceWord : FaceHostWord) (steps : List Unit) :
    (prodBitEncoding Raw Words).encode ((rawFaceProductPatchProgram product trace product_word traceWord).run steps) =
      facePatchCodeBits.encode (labelledFaceProductPatch product trace product_word traceWord steps.length) := by
  rw [rawFaceProductPatchProgram_exact]
  rfl

/-- The costed comb is a native raw-backed labelled replacement word. -/
def faceProductPatchProgram (product_word traceWord : FaceHostWord) :
    Program (List Unit) FacePatchCode Controls facePatchCodeBits := by
  let target (steps : List Unit) := labelledFaceProductPatch product trace product_word traceWord steps.length
  let raw : Program (List Unit) (RawShapeCode × List FaceHostWord) Controls (prodBitEncoding Raw Words) :=
    rawFaceProductPatchProgram product trace product_word traceWord
  have same (steps : List Unit) : (prodBitEncoding Raw Words).encode (raw.run steps) =
      facePatchCodeBits.encode (target steps) := rawFaceProductPatchProgram_bytes product trace product_word traceWord steps
  exact {
    run := target
    outputSize := PolynomialOutputSize.transport_encoding (inputMap := (id : List Unit → List Unit))
      target (fun _ => rfl) same raw.outputSize
    polytime := PolytimeComputable.transport_encoding (inputMap := (id : List Unit → List Unit))
      target (fun _ => rfl) same raw.polytime }

end SymPlGH.Record
