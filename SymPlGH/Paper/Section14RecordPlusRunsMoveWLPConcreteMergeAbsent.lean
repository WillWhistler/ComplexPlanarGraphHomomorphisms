module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeRowFull
public import SymPlGH.Paper.Section14RecordMoveWLPInvGood
public import SymPlGH.Paper.Section14RecordMoveWLPInvStart
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsRot

/-!
# The nodes written by the merge occur nowhere before it (Lemma 14.11, proof of Lemma 14.23)

The move for one term at the unshaded doubled leaf at `d` merges the bigon into the face beyond: from the record with
the emitted vector (`Record.wlpTrackRun`) it juxtaposes the emitted vector with the rotated old content of the face
beyond, closes the result along `U` and rotates it. The nodes of the program written from the closing on, the dual of
the node of `U` and the nodes of the last rotation, occur in no content of the record with the emitted vector and in
no port of the target items of its contents (`Record.wlpMerge_absent_all`).

The record after the juxtaposition (`Record.wlpCX₂`) refers backwards and its expressions refer below its program: the
emission (`Record.leafRun_wlpGood`), the rotation of the old content and the juxtaposition keep this. Its program and
its expressions are a prefix of those after the move, and every content of the record with the emitted vector is one
of its nodes: an old content, the emitted vector, or the rotated old content. So every content expands on the
program after the move as on the record after the juxtaposition, renamed, and a node written after it occurs neither
in the expansion nor in the ports of the items (`Record.absent_of_prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem nodeTagged_congr_wlpA {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.nodeTagged Cat K s' = Record.nodeTagged Cat K s := by
  funext c; unfold Record.nodeTagged; rw [exprLegs_congr_wlp hp he, hp, he]

section Absent

variable {Kt : OpenKit} {letters : List ℕ} {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt' letters bk Gen} {cT : ℕ → ℕ} {dT : Bool → ℕ → ℕ}

/-- **The record after the juxtaposition is a prefix of the move holding every content of the record with the
emitted vector** (see the head of the file). -/
theorem Record.wlpMerge_prefix (hK : K.DetachedLocal) {r r' : Record} {d : ℕ}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r') :
    WlpGood (r.wlpCX₂ ops (leafEmission ops cT dT) d).1 ∧ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.Extends r' ∧
      ∀ f, Record.faceContent (r.wlpTrackRun ops cT dT d r') f <
        (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.exprs.length := by
  have hI := H.stage
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  have hP : LeafForms r d := leafForms_of H.sound.2 hF
  obtain ⟨R, hR, hr'⟩ := Option.map_eq_some_iff.mp H.step
  obtain ⟨U, cz, th, hs⟩ := wlpStepDead_split H.step
  obtain ⟨-, hRp, hRe⟩ := wlpStep_faces hR hs
  have hr'p : r'.program = R.program := by rw [← hr']; rfl
  have hr'e : r'.exprs = R.exprs := by rw [← hr']; rfl
  -- the chain of records
  have e₀ : WlpExt (r.wlpC₀ (leafEmission ops cT dT) d) (r.wlpCX₁ ops (leafEmission ops cT dT) d).1 :=
    wlpRotStep_ext ops _ _ _
  have e₁ : WlpExt (r.wlpCX₁ ops (leafEmission ops cT dT) d).1 (r.wlpCX₂ ops (leafEmission ops cT dT) d).1 :=
    wlpJuxtStep_ext ops _ _ _
  have e₂ : WlpExt (r.wlpCX₂ ops (leafEmission ops cT dT) d).1 r' := by
    have h₁ : WlpExt (r.wlpCX₂ ops (leafEmission ops cT dT) d).1
        (r.wlpCX₃ ops (leafEmission ops cT dT) d U (r.leafNew (leafEmission ops cT dT) d)).1 :=
      wlpCloseStep_ext _ _ _ _
    have h₂ := wlpRotStep_ext ops (r.wlpCX₃ ops (leafEmission ops cT dT) d U (r.leafNew (leafEmission ops cT dT) d)).1
      (r.wlpCX₃ ops (leafEmission ops cT dT) d U (r.leafNew (leafEmission ops cT dT) d)).2
      (((r.leafNew (leafEmission ops cT dT) d) ++ r.wlpSuf d U).map r.wlpItemPair)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h₁.trans h₂
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rw [hr'p, hRp]; exact ha
    · rw [hr'e, hRe]; exact hb
  -- the emission
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -⟩⟩ := leafRun_grow ops cT r d
  obtain ⟨hp₀, he₀⟩ := leafEmission_with ops cT dT r d ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  have hp₀' : (r.wlpC₀ (leafEmission ops cT dT) d).program = (r.leafRun ops cT d).1.program := hp₀
  have he₀' : (r.wlpC₀ (leafEmission ops cT dT) d).exprs = (r.leafRun ops cT d).1.exprs := he₀
  have hBR : Backward r'.program := H.stage'.backward
  have hBL : Backward (r.leafRun ops cT d).1.program := by
    rw [← hp₀']
    obtain ⟨a, ha⟩ := (e₀.trans (e₁.trans e₂)).1
    rw [ha] at hBR
    exact backward_of_prefix_wlpA hBR
  have hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    show it.node < _
    refine faceWith_items_lt hI hF.bigon.1 it ((faceReading_mem_iff _ _).mp ?_)
    unfold Record.bigonPre at hit
    split at hit
    · simp at hit
    · exact List.mem_of_mem_take hit
  have hlU : ∀ x ∈ (leafNear (r.leafU d)).map r.wlpItemPair, x.1 < r.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact faceWith_items_lt hI hF.bigon.1 it (hF.bigonItems.symm.subset (List.mem_append_right _ hit))
  have hn : (r.bigonForm d).node < r.exprs.length := (fb_lt hI hP).1
  have hg : WlpGood r := ⟨hI.backward, hI.exprsBelow⟩
  obtain ⟨-, nE, gL, nL⟩ := Record.leafRun_wlpGood ops hK cT hg hn hl₁ hlU hBL
  have hEL : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.exprs.length ≤
      (r.leafRun ops cT d).1.exprs.length := by
    obtain ⟨-, ⟨me, hme⟩⟩ := wlpRotStep_ext ops
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
      (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
        ((r.leafAligned ops d).1.program.length + 1))
    have : (r.leafRun ops cT d).1.exprs =
        (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.exprs ++ me := hme
    rw [this, List.length_append]; omega
  have g₀ : WlpGood (r.wlpC₀ (leafEmission ops cT dT) d) := by
    refine ⟨by rw [hp₀']; exact gL.1, fun e he => ?_⟩
    rw [hp₀']; rw [he₀'] at he; exact gL.2 e he
  -- the rotation of the old content and the juxtaposition
  have hρ : (r.wlpCρ d).node < (r.wlpC₀ (leafEmission ops cT dT) d).exprs.length := by
    have h := (fρ_lt hI hP).1
    have e : (r.wlpC₀ (leafEmission ops cT dT) d).exprs.length = r.exprs.length +
        ((leafEmission ops cT dT).exprs r d).length := by simp [Record.wlpC₀]
    show (r.wlpFρ d).node < _
    rw [e]; omega
  have hpre : ∀ x ∈ (r.wlpPre d).map r.wlpItemPair, x.1 < (r.wlpC₀ (leafEmission ops cT dT) d).program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    have := wlpPre_lt hI hF.beyond.1 it hit
    show it.node < (r.program ++ (leafEmission ops cT dT).prog r d).length
    rw [List.length_append]; omega
  obtain ⟨g₁, l₁, -, n₁, -⟩ := wlpRotStep_val ops hK g₀ (r.wlpCρ d) hρ ((r.wlpPre d).map r.wlpItemPair) hpre
  have g₁' : WlpGood (r.wlpCX₁ ops (leafEmission ops cT dT) d).1 := g₁
  have n₁' : (r.wlpCX₁ ops (leafEmission ops cT dT) d).2.node < (r.wlpCX₁ ops (leafEmission ops cT dT) d).1.exprs.length := n₁
  have l₁' : (r.wlpC₀ (leafEmission ops cT dT) d).exprs.length ≤ (r.wlpCX₁ ops (leafEmission ops cT dT) d).1.exprs.length := l₁
  have hCE : r.wlpCE (leafEmission ops cT dT) d = (r.leafRun ops cT d).2 := rfl
  have hE' : (r.wlpCE (leafEmission ops cT dT) d).node < (r.wlpCX₁ ops (leafEmission ops cT dT) d).1.exprs.length := by
    rw [hCE]; rw [← he₀'] at nL; omega
  obtain ⟨g₂, l₂, -, -, -⟩ := wlpJuxtStep_val ops hK g₁' (r.wlpCE (leafEmission ops cT dT) d)
    (r.wlpCX₁ ops (leafEmission ops cT dT) d).2 hE' n₁'
  have g₂' : WlpGood (r.wlpCX₂ ops (leafEmission ops cT dT) d).1 := g₂
  have l₂' : (r.wlpCX₁ ops (leafEmission ops cT dT) d).1.exprs.length ≤
      (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.exprs.length := l₂
  refine ⟨g₂', ⟨e₂.1, e₂.2⟩, fun f => ?_⟩
  -- the contents of the record with the emitted vector
  obtain ⟨-, -, -, -, -, h6, -, h8, -, h10⟩ := Record.wlpTrackRun_fields ops cT dT (F := r') hF
  have hL0 : (r.leafRun ops cT d).1.exprs.length ≤ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.exprs.length := by
    rw [← he₀']; omega
  have hold : ∀ g, Record.faceContent r g < (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.exprs.length := by
    intro g
    have hr0 : r.exprs.length ≤ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.exprs.length := by
      have e : (r.wlpC₀ (leafEmission ops cT dT) d).exprs.length = r.exprs.length +
          ((leafEmission ops cT dT).exprs r d).length := by simp [Record.wlpC₀]
      omega
    by_cases hg : g < r.faces.length
    · obtain ⟨its, hits, -⟩ := hI.contentItems (r.faces.getD g ([], [], 0))
        (by rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg)
      have := exprLegs_lt_of_some hits
      unfold Record.faceContent; omega
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < _
      omega
  by_cases hb : f = r.wlpBigonIdx d
  · subst hb
    rw [h8]
    unfold Record.wlpRunBigonNode
    split
    · show (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2.node < _
      omega
    · omega
  by_cases hy : f = r.wlpBeyondIdx d
  · subst hy
    rw [h10]
    unfold Record.wlpRunBeyondNode
    split
    · obtain ⟨its, hits, -⟩ := hI.contentItems _ hF.beyond.1
      have := exprLegs_lt_of_some hits
      have hr0 : r.exprs.length ≤ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.exprs.length := by
        have e : (r.wlpC₀ (leafEmission ops cT dT) d).exprs.length = r.exprs.length +
            ((leafEmission ops cT dT).exprs r d).length := by simp [Record.wlpC₀]
        omega
      omega
    · show (r.wlpCX₁ ops (leafEmission ops cT dT) d).2.node < _
      omega
  · have := h6 f hb hy
    have e : Record.faceContent (r.wlpTrackRun ops cT dT d r') f = Record.faceContent r f := by
      unfold Record.faceContent; rw [this]
    rw [e]; exact hold f

/-- **The nodes written by the merge occur nowhere before it** (see the head of the file): a node of the program
after the move written after the juxtaposition occurs in no content of the record with the emitted vector and in no
port of the target items of its contents. -/
theorem Record.wlpMerge_absent_all (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hcov : Record.Covered Cat K r') :
    (∀ q, (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.program.length ≤ q → q < r'.program.length → ∀ f X,
      ¬ OccAt (Cat.plusProgram (r.wlpTrackRun ops cT dT d r').program)
        (Record.nodeTagged Cat K (r.wlpTrackRun ops cT dT d r')
          (Record.faceContent (r.wlpTrackRun ops cT dT d r') f))
        (Cat.flatAddr (r.wlpTrackRun ops cT dT d r').program q) X) ∧
    (∀ q, (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.program.length ≤ q → q < r'.program.length → ∀ f src t,
      (r.wlpTrackRun ops cT dT d r').exprLegs K (Record.faceContent (r.wlpTrackRun ops cT dT d r') f) =
        some (src, t) →
      ∀ w ∈ Cat.ports (r.wlpTrackRun ops cT dT d r').program t,
        portOccs (Cat.plusProgram (r.wlpTrackRun ops cT dT d r').program)
          (Cat.flatAddr (r.wlpTrackRun ops cT dT d r').program q) w = []) := by
  obtain ⟨g₂, hext, hc⟩ := Record.wlpMerge_prefix hK H
  obtain ⟨h1, h2, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := r') H.shape.faces
  refine ⟨fun q hq hq' f X => ?_, fun q hq hq' f src t hx w hw => ?_⟩
  · have := (Record.absent_of_prefix hCat hNew hK g₂ hext H.stage'.exprBackward hcov (hc f) hq hq').1 X
    rw [h1, nodeTagged_congr_wlpA h1 h2]
    exact this
  · rw [exprLegs_congr_wlp h1 h2] at hx
    rw [h1] at hw ⊢
    refine (Record.absent_of_prefix hCat hNew hK g₂ hext H.stage'.exprBackward hcov (hc f) hq hq').2 _ hx w ?_
    simp only [PlusCatalogue.ports, List.flatMap_append, List.mem_append] at hw ⊢
    exact Or.inr hw

end Absent

end SymPlGH.Paper.Section14Record
