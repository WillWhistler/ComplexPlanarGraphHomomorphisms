module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergedCover

/-!
# The faces away from the bigon after the shaded bigon are covered (proof of Lemma 14.23)

Along the two normal forms (`Record.sb_runD`) the records with the states and the faces away from the bigon keep the
cover of the faces (`faceCover_foldD`), from the record before the normal forms (`Record.sbW₀_cover`), when the entries
of these faces are made of runs of the contour of the trees before the normal forms and read no removed crossing
(`Record.sbW₁_cover`). The faces of the record after the move other than the merged face are these faces after the
steps, with the same contents, and their sides are sides of the trees after the move; so they are covered
(`Record.sbF_otherCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The faces away from the bigon after the steps of the normal forms. -/
def sbPostFaces (r : Record) (d : ℕ) : List (List ℕ × List (List RItem) × ℕ) :=
  facesAfter ((r.sbStepsT d).map TStep.step) (r.sbPreFaces d)

section Fold

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- **Along the normal forms the faces away from the bigon stay covered.** -/
theorem sbW₁_cover (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hRB : Backward (r.sbF d ops).program)
    (hpc : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d)) :
    ∃ σ' : NState, σ'.Eqv (treesState (r.sb d).rtrees (r.sbParts d).ny.2.1) ∧
      FaceCover Cat K ((r.sbR d ops).withState σ' (r.sbPostFaces d)) := by
  have hgrow : Record.ProgGrow r (r.sbR d ops) := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨⟨m ++ c, by show (r.sbF d ops).program = _; rw [hc, hm, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hP.covered, hgrow⟩
  have hR : FaceCover Cat K (r.sbR d ops) := faceCover_extend hCat hNew hK hI.growInv hgrow hP hFC
  have hW₀ : FaceCover Cat K (r.sbW₀ d ops) := (faceCover_iff_at _).mpr (sbW₀_cover ops hI h hR)
  have hle : r.program.length ≤ (treesState (r.sbPreTrees d) (r.sbS₀ d)).ws.length := by
    obtain ⟨⟨more, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
    show r.program.length ≤ (r.sbParts d).sLL.2.length
    rw [hm, List.length_append]; omega
  have hpre : ∃ more, (r.sbR d ops).program = (treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).ws ++ more := by
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨c, by show (r.sbF d ops).program = _; rw [hc, Record.sb_program]; rfl⟩
  obtain ⟨σ', hEq, -, hcov⟩ := faceCover_foldD E hF hRB (r.sbStepsT d) _ _ (r.sbPreFaces d)
    (Record.sb_runD h hI) hpre (sbW₀_stepInv hI d ops h hCat hNew hK hF hP.covered hRB) hle hpc hsu hW₀
  exact ⟨σ', hEq, hcov⟩

end Fold

/-! ## The faces of the record after the move -/

/-- The place among the faces away from the bigon of a face of the record after the move. -/
def sbOtherAt (r : Record) (d : ℕ) (f : ℕ) : ℕ := if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then f - 1 else f

theorem sbOthers_length : (r.sbOthers d).length = (r.sbOtherIdx d).length := by
  simp [Record.sbOthers, Record.sbOtherIdx]

theorem sbF_faces_other {f : ℕ} (hf : f < (r.sbF d ops).faces.length) (hne : f ≠ r.sbMi d) :
    r.sbOtherAt d f < (r.sbOtherIdx d).length ∧
      (r.sbF d ops).faces.getD f ([], [], 0) = (r.sbOthers d).getD (r.sbOtherAt d f) ([], [], 0) := by
  have hl := sbF_faces_length ops r d
  rw [hl] at hf
  have hmod : (r.sbF d ops).faces.getD f ([], [], 0) = (r.sb d).faces.getD f ([], [], 0) := by
    show ((r.sb d).faces.modify (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
      fun g => (g.1, g.2.1, (r.sbPipe d ops).contentOf 0)).getD f ([], [], 0) = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_modify]; exact hf), List.getElem_modify,
      List.getD_eq_getElem _ _ hf]
    rw [ite_eq_right_of_eq_false _ _ (by unfold sbMi at hne; simpa using fun e => hne e.symm)]
  rw [hmod]
  have hf' := hf
  unfold sbOtherAt
  unfold sbMi at hne
  rw [sb_faces] at hf' ⊢
  by_cases hc : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
  · simp only [hc, ↓reduceIte] at hne hf' ⊢
    simp only [List.length_cons] at hf'
    obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    rw [sbOthers_length] at hf'
    refine ⟨by omega, ?_⟩
    simp
  · simp only [hc, ↓reduceIte] at hne hf' ⊢
    rw [sb_faces] at hne
    simp only [hc, ↓reduceIte, List.length_append, List.length_singleton] at hf' hne
    have hlt : f < (r.sbOthers d).length := by omega
    refine ⟨by rw [← sbOthers_length]; exact hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
      List.getD_eq_getElem _ _ hlt]

theorem sbOthers_getD {j : ℕ} (hj : j < (r.sbOtherIdx d).length) :
    (r.sbOthers d).getD j ([], [], 0) = renumberFace (ubKeep r.graph d)
      (((r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0))).1,
        (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.1.map
          (fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d))),
        (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.2) := by
  unfold Record.sbOthers
  rw [List.getD_eq_getElem _ _ (by simpa [Record.sbOtherIdx] using hj), List.getElem_map]
  rfl

theorem sbPostFaces_getD {j : ℕ} (hj : j < (r.sbOtherIdx d).length) :
    (r.sbPostFaces d).getD j ([], [], 0) =
      (((r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0))).1,
        (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.1.map
          (fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d))),
        (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.2) := by
  unfold sbPostFaces facesAfter
  rw [List.getD_eq_getElem _ _ (by simpa [sbPreFaces_length] using hj), List.getElem_map]
  have e := r.sbPreFaces_getD d hj
  rw [List.getD_eq_getElem _ _ (by simpa [sbPreFaces_length] using hj)] at e
  rw [e, sbStepsT_step, List.map_map]
  rfl

section Transfer

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- **The faces of the record after the move other than the merged face are covered.** -/
theorem sbF_otherCover (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hRB : Backward (r.sbF d ops).program)
    (hpc : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d)) :
    ∀ f < (r.sbF d ops).faces.length, f ≠ r.sbMi d → FaceCoverAt (Cat := Cat) (K := K) (r.sbF d ops) f := by
  obtain ⟨σ', hEq, hcov⟩ := sbW₁_cover ops hI h hCat hNew hK hF hP hFC hRB hpc hsu
  set W₁ := (r.sbR d ops).withState σ' (r.sbPostFaces d) with hW₁
  -- the extensions
  have hgrow : Record.ProgGrow r (r.sbR d ops) := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨⟨m ++ c, by show (r.sbF d ops).program = _; rw [hc, hm, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hExt : r.Extends (r.sbF d ops) := by
    obtain ⟨new, hn, -⟩ := sbF_exprs r d ops
    exact ⟨hgrow.more, ⟨new, hn⟩⟩
  have hExtR : r.Extends (r.sbR d ops) := hgrow.extends
  have hon := itemsOn_of_wellTyped hI.typed
  have eTW : Record.nodeTagged Cat K W₁ = Record.nodeTagged Cat K (r.sbR d ops) := by
    have hp : W₁.program = (r.sbR d ops).program := rfl
    have he : W₁.exprs = (r.sbR d ops).exprs := rfl
    funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]
  have eLW : W₁.exprLegs K = (r.sbR d ops).exprLegs K := by
    have hp : W₁.program = (r.sbR d ops).program := rfl
    have he : W₁.exprs = (r.sbR d ops).exprs := rfl
    funext i; unfold Record.exprLegs; rw [hp, he]
  -- the trees after the move
  have hnd : (((r.sb d).rtrees.flatMap RTree.crossT).map Prod.fst).Nodup :=
    (List.nodup_append.mp ((keys_perm_flat _).nodup_iff.mp (Record.sb_keysNodup hI h))).1
  have hcr : ∀ x, x ∈ Record.crossingItems W₁ ↔ x ∈ Record.crossingItems (r.sbF d ops) := by
    intro x
    rw [hW₁, Record.withState_cross]
    show _ ↔ x ∈ (r.sb d).trees.flatMap RTree.crossingsKN
    rw [← crossT_kn_flat]
    simp only [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, (hEq.1 c).mp hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, (hEq.1 c).mpr hc, rfl⟩
  have hrd : ∀ x, x ∈ Record.readoutItems W₁ ↔ x ∈ Record.readoutItems (r.sbF d ops) := by
    intro x
    rw [hW₁, Record.withState_reads]
    exact hEq.2.1 x
  have hinv : ∀ κ, (Record.crossingInvs (r.sbF d ops)).lookup κ = (Record.crossingInvs W₁).lookup κ := by
    intro κ
    rw [hW₁, Record.withState_invs]
    show ((r.sb d).trees.flatMap RTree.crossingsKI).lookup κ = _
    rw [← crossT_ki_flat]
    exact (lookup_ki_eq hnd κ (fun c hc => (hEq.1 c).mp hc) (fun c hc _ => (hEq.1 c).mpr hc)).symm
  have hsd : ∀ κ c, Record.sideDual (r.sbF d ops) κ c = Record.sideDual W₁ κ c := by
    intro κ c; unfold Record.sideDual; rw [hinv]
  intro f hf hne
  obtain ⟨hj, hget⟩ := sbF_faces_other ops hf hne
  set j := r.sbOtherAt d f
  have hjW : j < W₁.faces.length := by
    show j < (r.sbPostFaces d).length
    simp [sbPostFaces, facesAfter, sbPreFaces_length]; exact hj
  set c := (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.2
  have hcF : Record.faceContent (r.sbF d ops) f = c := by
    unfold Record.faceContent; rw [hget, sbOthers_getD hj]; rfl
  have hcW : Record.faceContent W₁ j = c := by
    unfold Record.faceContent
    show ((r.sbPostFaces d).getD j ([], [], 0)).2.2 = c
    rw [sbPostFaces_getD hj]
  have hclt : c < r.exprs.length := by
    have hi := Record.sbOtherIdx_lt r d hj
    have hmem : r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨its, hits, -⟩ := hI.contentItems _ hmem
    exact Record.exprLegs_lt hits
  refine faceCoverAt_ofFace (r := W₁) (r' := r.sbF d ops) rfl hf hjW ?_ ?_ ?_ ?_ hcov
  · show ((r.sbF d ops).faces.getD f ([], [], 0)).2.1 = ((r.sbPostFaces d).getD j ([], [], 0)).2.1
    rw [hget, sbOthers_getD hj, sbPostFaces_getD hj]; rfl
  · rw [hcF, hcW, eTW, nodeTagged_extend hCat hK hI hP.covered hExt hclt,
      nodeTagged_extend hCat hK hI hP.covered hExtR hclt]
    rfl
  · rw [hcF, hcW, eLW, exprLegs_extend hK hExt hI.backward hI.exprsBelow hon c hclt,
      exprLegs_extend hK hExtR hI.backward hI.exprsBelow hon c hclt]
  · intro q κ c' sd hs _
    obtain ⟨h1, p', h2, h3⟩ := hs
    refine ⟨?_, p', ?_, ?_⟩
    · rcases h1 with ⟨p'', hm, hlt⟩ | ⟨p'', dd, hm, hd⟩
      · exact .inl ⟨p'', (hcr _).mp hm, hlt⟩
      · exact .inr ⟨p'', dd, (hrd _).mp hm, hd⟩
    · rcases h2 with hm | ⟨dd, hm⟩
      · exact .inl ((hcr _).mp hm)
      · exact .inr ⟨dd, (hrd _).mp hm⟩
    · rw [hsd]; exact h3

end Transfer

end Record

end SymPlGH.Paper.Section14Record
