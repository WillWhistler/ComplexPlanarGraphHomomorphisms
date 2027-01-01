module

public import SymPlGH.Paper.Section14RecordMoveShadedCupsPieces
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesOtherList
public import SymPlGH.Paper.Section14RecordMoveShadedFormsLengths
public import SymPlGH.Paper.Section14RecordMoveShadedPreWords
public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedCupsHyps
public import SymPlGH.Paper.Section14RecordContentGStateInit

/-!
# The merged content after the shaded bigon with its forms (proof of Lemma 14.23, `Boxes`)

The merged content written by the pipeline of the shaded bigon with its forms agrees with the content of the closings
of the merged face of `Record.sb` (`SbAt.merged_agree`): the pipeline builds the content of the closings of the merged
value of the two contents across the bigon (`sbPipe_spec`), and that is the content of the merged face of
`Record.sb` (`Record.sb_agree_bare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The two faces across the bigon are faces of the record.** -/
theorem faces_mem (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    r.sbF₁ d ∈ r.faces ∧ r.sbF₂ d ∈ r.faces := by
  refine ⟨?_, ?_⟩
  · unfold Record.sbF₁; rw [List.getD_eq_getElem _ _ h.faceShape.i₁_lt]; exact List.getElem_mem _
  · unfold Record.sbF₂; rw [List.getD_eq_getElem _ _ h.faceShape.i₂_lt]; exact List.getElem_mem _

/-- **The two faces across the bigon have different contents.** -/
theorem contents_ne (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) : (r.sbF₁ d).2.2 ≠ (r.sbF₂ d).2.2 := by
  intro hc
  apply h.faceShape.ne
  have hnd := h.run.contentsFree.1
  have l₁ := h.faceShape.i₁_lt
  have l₂ := h.faceShape.i₂_lt
  have g₁ : (r.sbF₁ d).2.2 = (r.faces.map fun f => f.2.2)[faceOf r (r.graph.sbQ d)]'(by simpa using l₁) := by
    simp [Record.sbF₁, List.getElem?_eq_getElem l₁]
  have g₂ : (r.sbF₂ d).2.2 = (r.faces.map fun f => f.2.2)[faceOf r (r.graph.sbP d)]'(by simpa using l₂) := by
    simp [Record.sbF₂, List.getElem?_eq_getElem l₂]
  rw [g₁, g₂] at hc
  exact (List.Nodup.getElem_inj_iff hnd).mp hc

/-- **The merged content with its forms agrees with the content of the closings of the merged face of
`Record.sb`.** -/
theorem merged_agree (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) :
    NVal.AgreeL (nodeValue K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)) (nodeValue K (r.sb d) (r.sbCl d).2.2) := by
  obtain ⟨h₁, h₂⟩ := h.faces_mem
  have hon : ∀ p < (r.sb d).program.length, MagicBlocks.OnWord letters ((r.sb d).program.word p) :=
    (Record.sbScratch_gstate h.run h.forms hK h.on h.faceShape).on
  obtain ⟨hwL, hlL, hwI, hlI⟩ := Record.sb_pieceWords h.run d
  obtain ⟨H₁, H₂, H₆⟩ := Record.sb_pipe_words h.run d h₁ h₂ h.faceShape.q_mem h.faceShape.p_mem
  have H₇ : SbClosesFit (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1
        (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
        (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
        (itemsWord (r.sb d).program (r.sbIts₆ d)).length
        (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2)).tgt := by
    rw [Record.sb_mergedVal_eq h.run d h₁ h₂ h.faceShape.q_mem h.faceShape.p_mem h.R₁ h.R₂,
      ← (Record.sb_merged_agree hK h.run d h₁ h₂).1, Record.sb_pre_tgt hK h.run h.faceShape h.R₁ h.R₂]
    exact (sbPipe_words_blocks hK hdim PL ops hrot M hbl h.run h.forms h.on h.faceShape h.shape h.R₁ h.R₂
      h.blocks).2.2.2
  obtain ⟨fm, -, hnode, hagree, -⟩ := sbPipe_spec (r := r) (d := d) hK hdim PL ops M h.run h.forms hon h₁ h₂
    h.contents_ne hbl (Record.sb_pipeItems h.run d h₁ h₂) (Record.sb_pL_lt h.run d) (Record.sb_pI_lt h.run d)
    (Record.sb_stub_lt h.run d) hwL hlL hwI hlI H₁ H₂ H₆ H₇
  have hx := Record.sb_agree_bare h.run d hK h₁ h₂ h.faceShape.q_mem h.faceShape.p_mem h.R₁ h.R₂ hagree H₇
  rw [hnode] at hx
  exact hx

end SbAt

end SymPlGH.Paper.Section14Record
