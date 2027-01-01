module

public import SymPlGH.Paper.Section14RecordPlusRunsRotItemsChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedTrack
public import SymPlGH.Paper.Section14RecordMoveShadedFormsWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivKeyed
public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsRot

/-!
# The runs of the shaded bigon: the start of the row (Lemma 14.39(d))

The runs of the diagram go over to the record after the shaded bigon along a row of operations on records with the
program and the expressions of the move. The row starts at the record after the re-rooting (`Record.sbRr`) with the
expressions of the move (`Record.sbRrE`). This file collects what the rows of the rotations and the cups use:

* the stages of the pipeline of the merged content (`Record.sbPr₁` … `Record.sbPr₄`), each extended by the record
  after the move (`Record.sbPipe_stages`), with their forms and their found contents;
* the record `Record.sbRrE`: the program and the expressions of the move, the trees and the items of the re-rooting;
  it is well typed and covered with the record after the move, and its two faces across the bigon are tracked
  (`Record.FaceTrack`), the first reading the items past which it is rotated first (`Record.sbRrE_track₁`), the
  second likewise (`Record.sbRrE_track₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The stages of the pipeline -/

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

/-- The pipeline after the first rotation. -/
def sbPr₁ : Record := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) (r.sbScratch d)

/-- The pipeline after the second rotation. -/
def sbPr₂ : Record := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) (r.sbPr₁ d ops)

/-- The pipeline after the first wrap. -/
def sbPr₃ : Record := Record.sbWrapF ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 (r.sbPr₂ d ops)

/-- The pipeline after the second wrap. -/
def sbPr₄ : Record := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 (r.sbPr₃ d ops)

/-- **The record of the start of the row**: the record after the re-rooting with the expressions of the move. -/
def sbRrE : Record := { r.sbRr d ops with exprs := (r.sbF d ops).exprs }

theorem sbPipe₆_eq_pr : r.sbPipe₆ d ops = Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf)
    (((r.sbPr₄ d ops).sbJuxt ops 1 0).dropFace 0) := rfl

theorem sbRrE_program : (r.sbRrE d ops).program = (r.sbF d ops).program := rfl
theorem sbRrE_exprs : (r.sbRrE d ops).exprs = (r.sbF d ops).exprs := rfl
theorem sbRrE_faces : (r.sbRrE d ops).faces =
    r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2) := rfl
theorem sbRrE_vertexTrees : (r.sbRrE d ops).vertexTrees = (r.sbRr d ops).vertexTrees := rfl
theorem sbRrE_stretches : (r.sbRrE d ops).stretches = r.stretches := rfl
theorem sbRrE_itemWord : (r.sbRrE d ops).itemWord = (r.sbRr d ops).itemWord := rfl
theorem sbRrE_itemOf : (r.sbRrE d ops).itemOf = (r.sbRr d ops).itemOf := rfl

end Record

/-! ## Facts on the stages -/

section Stages

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

theorem sbF_extends_of_pipe {R : Record} (h : R.Extends (r.sbPipe d ops)) : R.Extends (r.sbF d ops) :=
  ⟨h.program, h.exprs⟩

include Cat in
/-- **The stages of the pipeline**: their forms below their expressions, the contents of the two faces of the
scratch record found and kept apart along the stages, each stage extended by the record after the move. -/
theorem Record.sbPipe_stages (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) :
    (∀ h ∈ (r.sbScratch d).forms, h.node < (r.sbScratch d).exprs.length) ∧
    (r.sbScratch d).Found 0 ∧ (r.sbScratch d).Found 1 ∧ 2 ≤ (r.sbScratch d).faces.length ∧
    (∀ h ∈ (r.sbPr₁ d ops).forms, h.node < (r.sbPr₁ d ops).exprs.length) ∧
    (r.sbPr₁ d ops).Found 1 ∧ 2 ≤ (r.sbPr₁ d ops).faces.length ∧
    (r.sbPr₁ d ops).contentOf 1 = (r.sbF₂ d).2.2 ∧
    (∀ h ∈ (r.sbPr₂ d ops).forms, h.node < (r.sbPr₂ d ops).exprs.length) ∧
    (r.sbPr₂ d ops).Found 0 ∧ (r.sbPr₂ d ops).Found 1 ∧ 2 ≤ (r.sbPr₂ d ops).faces.length ∧
    (r.sbPr₂ d ops).contentOf 0 = (r.sbPr₁ d ops).contentOf 0 ∧
    (∀ h ∈ (r.sbPr₃ d ops).forms, h.node < (r.sbPr₃ d ops).exprs.length) ∧
    (r.sbPr₃ d ops).Found 1 ∧ 2 ≤ (r.sbPr₃ d ops).faces.length ∧
    (r.sbPr₃ d ops).contentOf 1 = (r.sbPr₂ d ops).contentOf 1 ∧
    (∀ h ∈ (r.sbPr₄ d ops).forms, h.node < (r.sbPr₄ d ops).exprs.length) ∧
    (r.sbPr₄ d ops).contentOf 0 = (r.sbPr₃ d ops).contentOf 0 ∧
    r.Extends (r.sbF d ops) ∧ (r.sbScratch d).Extends (r.sbF d ops) ∧ (r.sbPr₁ d ops).Extends (r.sbF d ops) ∧
    (r.sbPr₂ d ops).Extends (r.sbF d ops) ∧ (r.sbPr₃ d ops).Extends (r.sbF d ops) ∧
    (r.sbPr₄ d ops).Extends (r.sbF d ops) := by
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  set r₀ := r.sbScratch d with hr₀
  have hn₀ : ∀ h ∈ r₀.forms, h.node < r₀.exprs.length := fun h hh => (hfs.1 h hh).1
  have hfl₀ : 2 ≤ r₀.faces.length := by show 2 ≤ (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).length; simp
  have hc₀ : r₀.contentOf 0 = (r.sbF₁ d).2.2 := rfl
  have hc₁ : r₀.contentOf 1 = (r.sbF₂ d).2.2 := rfl
  have hF₀ : r₀.Found 0 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁
    exact (r₀.found_iff 0).mpr ⟨g, hg, hgn.trans hc₀.symm⟩
  have hF₁ : r₀.Found 1 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂
    exact (r₀.found_iff 1).mpr ⟨g, hg, hgn.trans hc₁.symm⟩
  have hne₀ : r₀.contentOf 1 ≠ r₀.contentOf 0 := by
    rw [hc₀, hc₁]
    intro h
    apply hFS.ne
    have hnd := hI.contentsFree.1
    have e₁ : r.sbF₁ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)]'hFS.i₁_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]
    have e₂ : r.sbF₂ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'hFS.i₂_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]
    rw [e₁, e₂] at h
    have h' : (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'
        (by simpa using hFS.i₂_lt) = (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r
          (r.graph.sbQ d)]'(by simpa using hFS.i₁_lt) := by simpa using h
    exact ((List.Nodup.getElem_inj_iff hnd).mp h').symm
  set r₁ := r.sbPr₁ d ops with hr₁
  have A₁ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀
  have K₁ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀ (by omega)
  have hF₁₀ : r₁.Found 0 := K₁.found hF₀
  have hF₁₁ : r₁.Found 1 := K₁.foundOther 1 (by decide) hne₀ hF₁
  have hne₁ : r₁.contentOf 1 ≠ r₁.contentOf 0 := Record.FaceKeep.distinct hn₀ A₁ K₁ (by decide) hne₀ hF₁
  set r₂ := r.sbPr₂ d ops with hr₂
  have A₂ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
  have K₂ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
    (by rw [A₁.faces]; omega)
  have hF₂₁ : r₂.Found 1 := K₂.found hF₁₁
  have hF₂₀ : r₂.Found 0 := K₂.foundOther 0 (by decide) hne₁.symm hF₁₀
  have hne₂ : r₂.contentOf 0 ≠ r₂.contentOf 1 := Record.FaceKeep.distinct A₁.nodes A₂ K₂ (by decide) hne₁.symm hF₁₀
  set r₃ := r.sbPr₃ d ops with hr₃
  have A₃ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have K₃ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes (fi := 0)
    (by rw [A₂.faces, A₁.faces]; omega) (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have hF₃₁ : r₃.Found 1 := K₃.foundOther 1 (by decide) hne₂.symm hF₂₁
  have hF₃₀ : r₃.Found 0 := K₃.found hF₂₀
  have hne₃ : r₃.contentOf 1 ≠ r₃.contentOf 0 := Record.FaceKeep.distinct A₂.nodes A₃ K₃ (by decide) hne₂.symm hF₂₁
  set r₄ := r.sbPr₄ d ops with hr₄
  have A₄ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes 1 (r.sbIPieces d) (r.sbParts d).sI.1
  have K₄ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes (fi := 1)
    (by rw [A₃.faces, A₂.faces, A₁.faces]; omega) (r.sbIPieces d) (r.sbParts d).sI.1
  have hfl₄ : 1 < r₄.faces.length := by
    have e : r₄.faces.length = r₀.faces.length := A₄.faces.trans (A₃.faces.trans (A₂.faces.trans A₁.faces))
    omega
  obtain ⟨J₁, -, J₃, -⟩ := Record.sbJuxt_exp (Cat := Cat) (K := K) ops A₄.nodes hfl₄ (K₄.found hF₃₁)
    (K₄.foundOther 0 (by decide) hne₃.symm hF₃₀)
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0 with hr₅
  have hn₅ : ∀ h ∈ r₅.forms, h.node < r₅.exprs.length := J₃
  set r₆ := Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) r₅
    with hr₆
  have A₆ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) hn₅
  have E₀₆ : r₀.Extends r₆ :=
    A₁.ext.trans_mg (A₂.ext.trans_mg (A₃.ext.trans_mg (A₄.ext.trans_mg (J₁.trans_mg
      ((extends_of_program (s := r₄.sbJuxt ops 1 0) (s' := r₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg A₆.ext)))))
  have A₇ := Record.FaceStepE.sbCloses (Cat := Cat) (K := K) (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) A₆.nodes (fun x hx => lt_of_lt_of_le (Record.sb_stub_lt hI d x hx) E₀₆.programLength_le)
  have hR : r₆.Extends (r.sbPipe d ops) := A₇.ext
  have E₆ : r₆.Extends (r.sbF d ops) := sbF_extends_of_pipe ops hR
  have E₅ : r₅.Extends (r.sbF d ops) := A₆.ext.trans_mg E₆
  have E₄' : (r₄.sbJuxt ops 1 0).Extends (r.sbF d ops) :=
    (extends_of_program (s := r₄.sbJuxt ops 1 0) (s' := r₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg E₅
  have E₄ : r₄.Extends (r.sbF d ops) := J₁.trans_mg E₄'
  have E₃ : r₃.Extends (r.sbF d ops) := A₄.ext.trans_mg E₄
  have E₂ : r₂.Extends (r.sbF d ops) := A₃.ext.trans_mg E₃
  have E₁ : r₁.Extends (r.sbF d ops) := A₂.ext.trans_mg E₂
  have E₀ : r₀.Extends (r.sbF d ops) := A₁.ext.trans_mg E₁
  have Er : r.Extends (r.sbF d ops) :=
    (extends_of_program (s := r) (s' := r₀) (Record.sb_extends hI d).program rfl).trans_mg E₀
  have e₁ : r₁.faces.length = r₀.faces.length := A₁.faces
  have e₂ : r₂.faces.length = r₀.faces.length := A₂.faces.trans A₁.faces
  have e₃ : r₃.faces.length = r₀.faces.length := A₃.faces.trans (A₂.faces.trans A₁.faces)
  exact ⟨hn₀, hF₀, hF₁, hfl₀, A₁.nodes, hF₁₁, by omega, (A₁.other 1 (by decide)).trans hc₁,
    A₂.nodes, hF₂₀, hF₂₁, by omega, A₂.other 0 (by decide),
    A₃.nodes, hF₃₁, by omega, A₃.other 1 (by decide),
    A₄.nodes, A₄.other 0 (by decide), Er, E₀, E₁, E₂, E₃, E₄⟩

include Cat in
theorem Record.sb_extends_sbF (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) :
    r.Extends (r.sbF d ops) :=
  (Record.sbPipe_stages (Cat := Cat) (K := K) ops hI hfs hFS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Stages

/-! ## The record of the start of the row -/

section Start

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

theorem Record.sbRrE_getD {i : ℕ} (hi : i < r.faces.length) :
    (r.sbRrE d ops).faces.getD i ([], [], 0) = ((r.faces.getD i ([], [], 0)).1,
      (r.faces.getD i ([], [], 0)).2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))),
      (r.faces.getD i ([], [], 0)).2.2) := by
  rw [Record.sbRrE_faces, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem Record.sbRrE_content (i : ℕ) : Record.faceContent (r.sbRrE d ops) i = Record.faceContent r i := by
  unfold Record.faceContent
  rw [Record.sbRrE_faces, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[i]? <;> rfl

theorem Record.sbRrE_wellTyped (hT : (r.sbF d ops).WellTyped K) : (r.sbRrE d ops).WellTyped K :=
  wellTyped_congr_wlp rfl rfl hT

theorem Record.sbRrE_covered (hc : Record.Covered Cat K (r.sbF d ops)) : Record.Covered Cat K (r.sbRrE d ops) := hc

variable (hI : RunInv K r) (h : SBShape r d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
include Cat hI h hfs hFS

/-- **A face of the record is tracked at the start of the row**, read through the re-rooting. -/
theorem Record.sbRrE_track {i : ℕ} (hi : i < r.faces.length) (hK : K.DetachedLocal) :
    ∃ ta : List Item, Record.FaceTrack K (r.sbRrE d ops) i
      ((Record.faceReading (r.faces.getD i ([], [], 0))).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta := by
  set f := r.faces.getD i ([], [], 0) with hf
  have hm : f ∈ r.faces := by rw [hf, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  obtain ⟨its, hl, -⟩ := hI.contentItems f hm
  have hc : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  obtain ⟨src, tgt, hlg, -, ht, hon⟩ := hI.typed f.2.2 hc
  rw [hl] at hlg
  cases hlg
  have hEr : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hEs : r.Extends (r.sbRrE d ops) := ⟨hEr.program, hEr.exprs⟩
  obtain ⟨more, hmore⟩ := hEs.program
  have hcontent : Record.faceContent (r.sbRrE d ops) i = f.2.2 := by
    rw [Record.sbRrE_content]; rfl
  refine ⟨its.flatten, ⟨by rw [Record.sbRrE_faces, List.length_map]; exact hi, ?_, ?_, ?_, ?_⟩⟩
  · rw [Record.sbRrE_getD ops hi, faceReading_mapItems]
  · rw [hcontent, exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hc, hl]
  · rw [hmore, itemsWord_append_prog _ _ _ (fun it hit => hon it (by simpa using hit)), ht,
      hI.contentWord f hm, List.flatMap_map]
    refine (List.flatMap_congr fun it hit => ?_).symm
    rw [Record.sbRrE_itemWord]
    exact Record.sbRr_itemWord hI h ops (List.mem_flatMap.mpr ⟨f, hm, (faceReading_mem_iff _ _).mp hit⟩)
  · have hnd := vac_pairs_face hI.keyed hm
    have hlt : ∀ it ∈ Record.faceReading f, it.key < r.sbKeyBound := fun it hit =>
      key_lt_of_allItems' (List.mem_flatMap.mpr ⟨f, hm, (faceReading_mem_iff _ _).mp hit⟩)
    rw [List.map_map]
    refine (hnd.of_map _).map_on fun a ha b hb e => ?_
    exact List.inj_on_of_nodup_map hnd ha hb (relabel_vacPair_inj (hlt a ha) (hlt b hb) e)

/-- **The first face across the bigon at the start of the row** reads the items past which it is rotated, then
the rest. -/
theorem Record.sbRrE_track₁ (hK : K.DetachedLocal) :
    ∃ ta : List Item, Record.FaceTrack K (r.sbRrE d ops) (r.sbI₁ d)
      ((r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        (r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta := by
  obtain ⟨ta, ht⟩ := Record.sbRrE_track (Cat := Cat) ops hI h hfs hFS hFS.i₁_lt hK
  have e : Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRot₁ d ++ r.sbY₁ d :=
    Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₁_mem hFS)) hFS.q_mem
      (stretchItemsOf (r.sbParts d).I).length
  rw [e, List.map_append] at ht
  exact ⟨ta, ht⟩

/-- **The second face across the bigon at the start of the row** reads the items past which it is rotated, then
the rest. -/
theorem Record.sbRrE_track₂ (hK : K.DetachedLocal) :
    ∃ ta : List Item, Record.FaceTrack K (r.sbRrE d ops) (r.sbI₂ d)
      ((r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        ((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
          (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))) ta := by
  obtain ⟨ta, ht⟩ := Record.sbRrE_track (Cat := Cat) ops hI h hfs hFS hFS.i₂_lt hK
  have e : Record.faceReading (r.faces.getD (r.sbI₂ d) ([], [], 0)) = r.sbRot₂ d ++ (r.sbRest₂ d ++ r.sbZ₂ d) :=
    Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₂_mem hFS)) hFS.p_mem
      (stretchItemsOf (r.sbParts d).J).length
  rw [e, List.map_append, List.map_append] at ht
  exact ⟨ta, ht⟩

end Start

end SymPlGH.Paper.Section14Record
