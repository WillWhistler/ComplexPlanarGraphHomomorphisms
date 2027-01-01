module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassBelowFlip
public import SymPlGH.Paper.Section14RecordPlusRunsRotStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentCover
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvKeys

/-!
# A face listed from another dart keeps the invariant of the expansion (Theorem 14.10, `Clearing`; Lemma 14.23)

The face `fi` listed from its `j`-th dart (`Record.relistPlain`): the record with the rotated content appended to
its expressions has the diagram of `r`, and the relisted record is its content of `fi` rotated in its face, the
reading moved along (`Record.rotContent_step`). So it keeps the runs of the diagram and the cover of the faces; the
stored forms of the other faces keep their runs (`Record.formRuns_lift_sep`). So listing a face from another dart
keeps the invariant of the expansion and the cover of the faces (`plusInvCover_relistPlain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {fi j : ℕ}

/-- **A face listed from another dart keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_relistPlain (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (hS : StageInv K letters r) (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.relistPlain fi j) ∧ FaceCover Cat K (r.relistPlain fi j) := by
  have hSV := relistPlain_stageInv hS hK hfi hj
  set G : Record := r.pushExpr (r.relistNode fi j) with hG
  set V := r.relistPlain fi j with hV
  have hc := relist_content_lt hS hfi
  have hmem := faceGet_mem hfi
  -- the record with the rotated content appended
  have hlt : ∀ f, Record.faceContent r f < r.exprs.length := by
    intro f
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf)
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact lt_of_exprLegs_some hl
    · show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]; show 0 < _; omega
  have hSD : Record.SameDiagram Cat K r G := Record.sameDiagram_grow htr hCat hK hS.backward hS.typed hS.exprsBelow
    hS.exprBackward hP.1.covered rfl rfl rfl rfl rfl hlt
  have hEG : r.Extends G := ⟨⟨[], by simp [hG, Record.pushExpr]⟩, ⟨_, rfl⟩⟩
  have hlegsG : ∀ f, G.exprLegs K (Record.faceContent G f) = r.exprLegs K (Record.faceContent r f) := fun f =>
    exprLegs_extend (K := K) hK hEG hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ (hlt f)
  have hRG := hSD.plusRunInvW hP.1.runs
  have hFG := hSD.face_cover hlegsG hP.2
  have hcovV : Record.Covered Cat K V := by
    intro e he
    rw [relistPlain_exprs, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hP.1.covered e he
    · trivial
  have hcovG : Record.Covered Cat K G := hcovV
  have hTG : G.WellTyped K := hSV.typed
  -- the rotation
  obtain ⟨TA, TB, hl, hlen, hne, hon, hwA, hwB, -⟩ := relistPlain_split hS hfi hj
  have hfcG : Record.faceContent G fi = (r.faceGet fi).2.2 := rfl
  have hread : Record.faceReading (G.faces.getD fi ([], [], 0)) = r.relistFront fi j ++ r.relistBack fi j :=
    relist_reading hj
  have hperm : ((r.relistFace fi j r.exprs.length).2.1.flatten).Perm ((G.faces.getD fi ([], [], 0)).2.1.flatten) := by
    refine ((faceReading_perm _).symm.trans ?_).trans (faceReading_perm _)
    rw [relist_reading' hj, hread]; exact List.perm_append_comm
  have hnd : ((r.relistFront fi j ++ r.relistBack fi j).map RItem.vacPair).Nodup := by
    rw [← hread]; exact vac_pairs_face hS.keyed hmem
  have hw : itemsWord G.program (TA ++ TB) = (r.relistFront fi j ++ r.relistBack fi j).flatMap G.itemWord := by
    rw [show itemsWord G.program (TA ++ TB) = itemsWord r.program TA ++ itemsWord r.program TB by
      simp [itemsWord]; rfl, List.flatMap_append, hwA, hwB]; rfl
  obtain ⟨T₁, T₂, hsp, hlc', -, -, hrc⟩ := Record.rotContent_step (Cat := Cat) (s := G) (V := V) (fi := fi)
    (fV := r.relistFace fi j r.exprs.length) (A₁ := r.relistFront fi j) (A₂ := r.relistBack fi j)
    (c' := r.exprs.length) (n := r.relistLetters fi j) (ta := TA ++ TB)
    hWL hOW hTG hcovG rfl rfl rfl rfl rfl hfi rfl hread (relist_reading' hj _) hperm
    (by show (r.exprs ++ [r.relistNode fi j])[r.exprs.length]? = _; simp [Record.relistNode]; rfl) hc
    (by rw [hlegsG]; exact hl) rfl hw hnd (hFG fi (show fi < G.faces.length from hfi))
  have hRV := hrc.plusRunInvW hRG
  have hFV : FaceCover Cat K V := hrc.face_cover hFG (fun f hf => by
      have e : Record.faceContent V f = Record.faceContent G f := by
        unfold Record.faceContent
        show ((r.faces.set fi _).getD f ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]; rfl
      rw [e]; rfl)
    (fun t ht => by
      have e : Record.faceContent V fi = r.exprs.length := by
        unfold Record.faceContent
        show ((r.faces.set fi _).getD fi ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfi]; rfl
      rw [e, show V.exprLegs K = G.exprLegs K from rfl, hlc'] at ht
      cases ht
      rw [ports_append]; rfl)
  -- the stored forms
  have hsh : ∀ q < r.program.length, Record.SharedLeaf K V q ↔ Record.SharedLeaf K r q := by
    intro q _
    have hn : ∀ x, x ∈ Record.itemNodes V ↔ x ∈ Record.itemNodes r := by
      intro x
      unfold Record.itemNodes
      have hall : V.allItems.Perm r.allItems := by
        show (V.faces.flatMap fun f => f.2.1.flatten).Perm (r.faces.flatMap fun f => f.2.1.flatten)
        rw [show V.faces = r.faces.set fi (r.relistFace fi j r.exprs.length) from rfl]
        refine flatMap_set_perm_rs (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) r.faces hfi ?_
        rw [← List.getD_eq_getElem _ ([], [], 0) hfi]; exact hperm
      simp only [List.mem_append, List.mem_map, hall.mem_iff]; rfl
    unfold Record.SharedLeaf Record.PortFree
    rw [show V.exprs = r.exprs ++ [r.relistNode fi j] from rfl, List.flatMap_append]
    simp only [Record.relistNode, List.flatMap_cons, List.flatMap_nil, ENode.portRoots, List.append_nil]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun x hx => h2 x ((hn x).mpr hx)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun x hx => h2 x ((hn x).mp hx)⟩
  have hEV : r.Extends V := ⟨⟨[], by simp [hV]⟩, ⟨_, rfl⟩⟩
  have hFR : Record.FormsRun Cat K V := by
    intro fm hfm f hf hcf
    have hfm' : fm ∈ r.forms ∧ fm.node ≠ (r.faceGet fi).2.2 := by
      have := (List.mem_filter.mp hfm); simpa using this
    obtain ⟨src, tgt, hnl, hml⟩ := hS.formItems fm hfm'.1
    have hnlt := lt_of_exprLegs_some hnl
    have hmlt := lt_of_exprLegs_some hml
    have hff : f ≠ fi := by
      intro hf'
      subst f
      have e : Record.faceContent V fi = r.exprs.length := by
        unfold Record.faceContent
        show ((r.faces.set fi _).getD fi ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfi]; rfl
      omega
    have e : Record.faceContent V f = Record.faceContent r f := by
      unfold Record.faceContent
      show ((r.faces.set fi _).getD f ([], [], 0)).2.2 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hff)]; rfl
    have hfr : f < r.faces.length := by rw [show V.faces.length = r.faces.length by simp [hV, relistPlain_faces]] at hf; exact hf
    exact Record.formRuns_lift_sep htr hCat hNew hK hS.growInv hP.1.covered hEV hSV.backward
      (fun e he => hS.exprsBelow e he) hsh hcovV hSV.belowSep hfm hmlt hnlt
      (hP.1.forms fm hfm'.1 f hfr (by rw [← e]; exact hcf))
  exact ⟨⟨hRV, hcovV, hFR⟩, hFV⟩

end SymPlGH.Paper.Section14Record
