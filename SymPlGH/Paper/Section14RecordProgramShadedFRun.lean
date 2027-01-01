module

public import SymPlGH.Paper.Section14RecordProgramShadedF

/-!
# The machine of the shaded bigon with the stored forms computes the move (Lemma 14.9(a), proof of Lemma 14.23)

`sbFP` computes `Record.sbF` on every record of the shape of the run (`sbFP_run`), and guarded by the shape the move
`fun r d => some (r.sbF d ops)` on every input (`shapedSbFP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run takeP takeP_run dropP dropP_run idxOfProgram idxOfProgram_run revProgram revProgram_run
  flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)
open LeafOp (slRP slDP slRP_run slDP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace SbF

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
  (x : MoveIn)

@[simp] theorem i₁_run : SbRec.i₁.run x = faceOf x.1 (x.1.graph.sbQ x.2) := by
  simp [SbRec.i₁, SbRec.Q, faceOfP_run]
@[simp] theorem i₂_run : SbRec.i₂.run x = faceOf x.1 (x.1.graph.sbP x.2) := by
  simp [SbRec.i₂, SbRec.P, faceOfP_run]
@[simp] theorem F₁_run : F₁.run x = x.1.sbF₁ x.2 := by simp [F₁, Record.sbF₁]
@[simp] theorem F₂_run : F₂.run x = x.1.sbF₂ x.2 := by simp [F₂, Record.sbF₂]

theorem restFaces_run : restFaces.run x = x.1.sbRestFaces x.2 := by
  simp only [restFaces, mapWithProgram_run, filterWithProgram_run, indicesP_run, facesP_run, slRP_run, notP_run, slOrP_run,
    eqP_run, entProgram_run, inProgram_run, i₁_run, i₂_run, getDP_run, Record.sbRestFaces]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases h1 : a = faceOf x.1 (x.1.graph.sbQ x.2) <;> by_cases h2 : a = faceOf x.1 (x.1.graph.sbP x.2) <;>
    simp [h1, h2]

variable (hs : x.1.graph.count ≤ x.1.graph.left.length + 1)
include hs

theorem scratchP_run : scratchP.run x = x.1.sbScratch x.2 := by
  simp only [scratchP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, slRP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, F₁_run, F₂_run, restFaces_run, programP_run,
    sbRecordP_run x hs, exprsP_run, formsP_run, qProgram_run, Record.sbScratch]

omit hs

@[simp] theorem readItems_run (l : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits)) :
    (readItems l).run x = (l.run x).map x.1.itemOf := by
  simp only [readItems, mapWithProgram_run]
  apply List.map_congr_left
  intro it _
  exact itemOfP_run (inProgram slRP) (entProgram ritemBits) (it, x)

theorem itI_run : SbRec.itI.run x = stretchItemsOf (x.1.sbParts x.2).I := by
  simp [SbRec.itI, sbIP_run]
theorem itJ_run : SbRec.itJ.run x = stretchItemsOf (x.1.sbParts x.2).J := by
  simp [SbRec.itJ, sbJP_run]

theorem rot₁_run : rot₁.run x = x.1.sbRot₁ x.2 := by
  simp [rot₁, Record.sbRot₁, itI_run, SbRec.Q]
theorem rot₂_run : rot₂.run x = x.1.sbRot₂ x.2 := by
  simp [rot₂, Record.sbRot₂, itJ_run, SbRec.P]
theorem rest₂_run : rest₂.run x = x.1.sbRest₂ x.2 := by
  simp [rest₂, Record.sbRest₂, itJ_run, SbRec.P]

variable (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
include hW hR

theorem rotI_run (rec : Program MoveIn Record moveInBits recordData) (fi : ℕ)
    (its : Program MoveIn (List Item) moveInBits (listBitEncoding itemBits)) :
    (rotI M Wb rec fi its).run x = Record.rotItems ops fi (its.run x) (rec.run x) := by
  simp only [rotI, Program.comp_run, Function.comp_apply, Program.fanout_run, natProgram_run]
  exact RotMachines.rotItemsP_run M.rot hW hR _ _ _

theorem wrap_run (rec : Program MoveIn Record moveInBits recordData) (fi : ℕ)
    (l : Program MoveIn (List ℕ) moveInBits LNB) (o : Program MoveIn (Option ℕ) moveInBits optNB) :
    (wrap M Wb rec fi l o).run x = Record.sbWrapF ops fi (l.run x) (o.run x) (rec.run x) := by
  simp only [wrap, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run]
  by_cases h : (o.run x).isSome = true
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    simp only [hp, Option.isSome_some, if_true, rotI_run M Wb x hW hR, singleProgram_run, nodeItemP_run, Program.comp_run,
      Function.comp_apply, optionGetD_run, Option.getD_some, sbCupsPP_run, natProgram_run, programP_run,
      Record.sbWrapF]
  · have hn : o.run x = none := by simpa using h
    simp only [hn, Option.isSome_none, Bool.false_eq_true, if_false, Record.sbWrapF]

theorem r₅_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (r₅ M Wb).run x =
      let r₂ := Record.rotItems ops 1 ((x.1.sbRot₂ x.2).map x.1.itemOf)
        (Record.rotItems ops 0 ((x.1.sbRot₁ x.2).map x.1.itemOf) (x.1.sbScratch x.2))
      let r₃ := Record.sbWrapF ops 0 (x.1.sbLeftPieces x.2) (x.1.sbParts x.2).sLL.1 r₂
      let r₄ := Record.sbWrapF ops 1 (x.1.sbIPieces x.2) (x.1.sbParts x.2).sI.1 r₃
      (r₄.sbJuxt ops 1 0).dropFace 0 := by
  have hSI := sbSI_run slRP slDP x
  have hSLL := sbSLL_run slRP slDP x
  simp only [Prod.ext_iff, slRP_run, slDP_run] at hSI hSLL
  simp only [r₅, dropFaceP_run, sbJuxtP_run, natProgram_run, wrap_run M Wb x hW hR, rotI_run M Wb x hW hR, readItems_run,
    rot₁_run, rot₂_run, scratchP_run x hs, sbLeftPiecesP_run, sbIPiecesP_run, hSI.1, hSLL.1, slRP_run, slDP_run]

theorem reading_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : SbRec.reading.run x = x.1.sbReading₀ x.2 := by
  simp only [SbRec.reading, flattenProgram_run, revProgram_run, mapWithProgram_run, SbRec.rrE, rerootItemP_run, inProgram_run, entProgram_run,
    SbRec.b, keyBoundP_run, SbRec.kx, SbRec.ky, Program.comp_run, Function.comp_apply, projectSecond_run,
    sbVxP_run slRP slDP x hs, sbVyP_run slRP slDP x hs, appP_run, SbRec.e₁', SbRec.e₂',
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, headLP_run, lastLP_run, SbRec.gEntries_run, SbRec.g₁,
    SbRec.g₂, endAtP_run, programP_run, leafFaceAtP_run, i₁_run, i₂_run, SbRec.Q, SbRec.P, sbQP_run, sbPP_run,
    ritemsP_run, sbXgP_run, sbYgP_run, dropP_run, lengthProgram_run, itI_run, itJ_run, dropLastProgram_run, natProgram_run,
    slRP_run, slDP_run, Record.sbReading₀, Record.sbMdarts, Record.sbE₁', Record.sbE₂', Record.sbG₁, Record.sbG₂,
    Record.sbF₁, Record.sbF₂, Record.sbRR, Record.faceReading, sbKeyBound_eq_keyBound]
  rfl

theorem stubs_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    SbRec.stubs.run x = NormStep.stubs (x.1.sbParts x.2).steps := by
  simp only [SbRec.stubs, stubsP_run, SbRec.normSteps, appP_run, Program.comp_run, Function.comp_apply,
    projectSecond_run, sbNxP_run slRP slDP x hs, sbNyP_run slRP slDP x hs, SBParts.steps, slRP_run, slDP_run]

set_option maxHeartbeats 1600000 in
theorem pipe_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : (pipe M Wb).run x = x.1.sbPipe x.2 ops := by
  have hSI := sbSI_run slRP slDP x
  simp only [Prod.ext_iff, slRP_run, slDP_run] at hSI
  simp only [pipe, sbClosesP_run, rotI_run M Wb x hW hR, r₅_run M Wb x hW hR hs, appP_run, ifProgram_run,
    Program.comp_run, Function.comp_apply, optionIsSome_run, hSI.1, singleProgram_run, nodeItemP_run, optionGetD_run,
    constant_run, readItems_run, rest₂_run, programP_run, sbRecordP_run x hs, natProgram_run, stubs_run (Wb := Wb) (x := x) (hW := hW) (hR := hR) (hs := hs),
    reading_run (Wb := Wb) (x := x) (hW := hW) (hR := hR) (hs := hs), Record.sbPipe]
  congr 2
  rcases (x.1.sbParts x.2).sI.1 with _ | p <;> rfl

end SbF

open SbF in
/-- **The machine computes the shaded bigon with the stored forms** on every record of the shape of the run. -/
theorem sbFP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) (x : MoveIn)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : (sbFP M Wb).run x = x.1.sbF x.2 ops := by
  simp only [sbFP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, setContentFacesP_run, ifProgram_run,
    slOrP_run, eqP_run, i₁_run, i₂_run, natProgram_run, subP_run, lengthProgram_run, facesP_run, sbRecordP_run x hs,
    contentOfP_run, pipe_run M Wb x hW hR hs, programP_run, exprsP_run, formsP_run, qProgram_run, Record.sbF,
    Bool.or_eq_true, decide_eq_true_eq]

/-- **The machine of the shaded bigon guarded by the shape.** -/
def shapedSbFP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram (opShapeP slRP) ((optionSome recordData).comp (sbFP M Wb)) (constant _ _ none)

/-- **The machine computes the guarded shaded bigon on every input.** -/
theorem shapedSbFP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) (r : Record) (d : ℕ) :
    (shapedSbFP M Wb).run (r, d) = shapedOp (fun r d => some (r.sbF d ops)) r d := by
  unfold shapedSbFP shapedOp
  simp only [ifProgram_run, opShapeP_run, slRP_run, constant_run, Program.comp_run, Function.comp_apply, optionSome_run]
  split_ifs with h
  · rw [sbFP_run M Wb hW hR (r, d) (of_decide_eq_true h)]
  · rfl

end SymPlGH.Paper.Section14Record
