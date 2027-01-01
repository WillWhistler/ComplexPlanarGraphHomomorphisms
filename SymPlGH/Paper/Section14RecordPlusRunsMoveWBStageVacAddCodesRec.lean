module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddFull
public import SymPlGH.Paper.Section14RecordPlusValueScalars

/-!
# The codes of the markers of the record after the addition (Theorem 14.10, Lemma 14.40)

The code of a marker of a face after the addition names a node below the content of that face in the record after
the vacuum step: the contents agree away from the face beyond, and there the content after the vacuum step is the
juxtaposition or its rotation, which lies above it. The contents of the record after the vacuum step have disjoint
sets of nodes below them (`vacFull_belowSep`), so markers of two faces carry distinct codes; with distinct codes inside
the disk and inside the face beyond, and the faces kept from the record after the first rotation, the markers after
the addition carry distinct codes (`Record.vacAdd_codes₃`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section CodesRec

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The markers after the addition carry distinct codes** (see the head of the file). -/
theorem Record.vacAdd_codes₃ (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) (htr : Cat.TransColour)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hcov : Record.Covered Cat K (r.vacTrack₃ ops i N fm fm₂))
    (hR₂ : PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (hinjD : ∀ e ∈ markers (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i))),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i))), e.2.1 = e'.2.1 → e = e')
    (hinjB : ∀ e ∈ markers (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)))),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)))), e.2.1 = e'.2.1 → e = e') :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) f')) → f < (r.vacTrack₃ ops i N fm fm₂).faces.length →
      f' < (r.vacTrack₃ ops i N fm fm₂).faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  set F := r.vacFull ops i with hFdef
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  have heF : s₃.exprs = F.exprs := rfl
  have hbF : s₃.below = F.below := below_congr_vac heF
  have hlenF : s₃.faces.length = F.faces.length := by
    set rf := vacRotStep ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
      (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂))) with hrf
    have hfF : F.faces = rf.1.faces.modify (r.vacFaceIdx (r.graph.vacKb i))
        (fun f => (f.1, f.2.1, rf.2.node)) := by
      rw [hFdef, vacFull_eq ops hfm hL hfm₂]; rfl
    have hrf1 : rf.1.faces = (r.vacDiskRec ops i N fm).faces := by
      rw [hrf, vacRotStep_faces, vacJuxtStep_faces, vacRotStep_faces]
    rw [hs₃, Record.vacTrack₃_length, hfF, List.length_modify, hrf1]
    show r.faces.length = (vacDiskStep _ _ _ _ _ _).faces.length
    rw [(vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))).2.2,
      List.length_modify, (vac_readings C (K.wire N)).1]
  obtain ⟨hcO, hcB⟩ := Record.vacAdd_fullContent ops C hfm hL hfm₂
  -- the content of the face beyond after the addition
  set rfJ := r.vacJ ops i N fm fm₂ with hrfJ
  have hc₃B : Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)) = rfJ.2.node := by
    unfold Record.faceContent
    rw [hs₃, Record.vacTrack₃_face ops hfj]
    unfold Record.vacFace₃; rw [if_neg (Ne.symm hne), if_pos rfl]
  have hJlt : rfJ.2.node < s₃.exprs.length := by
    have := hcov
    obtain ⟨he, -, -, -, h2⟩ := vacJuxtStep_eq ops N r.program.length
      (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂))
    have hext : (vacJuxtStep ops N r.program.length (vacRotStep ops r (r.vacSplit i (K.wire N)).1
        (r.vacDiskRec ops i N fm, fm₂))).1.Extends F := by
      rw [hFdef, vacFull_eq ops hfm hL hfm₂]
      unfold vacBeyondStep
      exact ((vacExt_rotStep ops r _ _).vacTrans (vacExt_setContent _ _ _)).vacTrans (vacExt_setForm _ _ _)
    obtain ⟨new, hnew⟩ := hext.exprs
    show (vacJuxtStep _ _ _ _).2.node < F.exprs.length
    rw [h2, hnew, he, List.length_append, List.length_append]; simp [vacJuxtNodes, juxtNodes]; omega
  set L := F.exprs.length + 1 with hL'
  have hsub : ∀ f < s₃.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ f)),
      (legOfCode e.2.1).1 ∈ F.below L (Record.faceContent F f) := by
    intro f hf e he
    by_cases hB : f = r.vacFaceIdx (r.graph.vacKb i)
    · subst hB
      rw [hc₃B] at he
      have h1 := markers_code_reach htr hcov _ e he
      rw [hbF] at h1
      rw [hcB]
      by_cases hY : (r.vacSplit i (K.wire N)).2 = []
      · have e0 : vacRotStep ops r (r.vacSplit i (K.wire N)).2 rfJ = rfJ := by unfold vacRotStep; rw [if_pos hY]
        show (legOfCode e.2.1).1 ∈ F.below L (vacRotStep ops r (r.vacSplit i (K.wire N)).2 rfJ).2.node
        rw [e0]
        exact below_mono F (by rw [heF] at hJlt; omega) _ _ h1
      · have heq := vacRotStep_eq ops r hY rfJ
        have hrotE : (vacRotStep ops r (r.vacSplit i (K.wire N)).2 rfJ).1.exprs[rfJ.1.exprs.length + 4]? =
            some (.rotate rfJ.2.node (itemsLetters' r (r.vacSplit i (K.wire N)).2)) := by
          rw [heq]; exact pushExprs_getElem? _ _ 4 _ rfl
        have hnodeE : (vacRotStep ops r (r.vacSplit i (K.wire N)).2 rfJ).2.node = rfJ.1.exprs.length + 4 := by
          rw [heq]; rfl
        have hext : (vacRotStep ops r (r.vacSplit i (K.wire N)).2 rfJ).1.Extends F := by
          rw [hFdef, vacFull_eq ops hfm hL hfm₂]; unfold vacBeyondStep
          exact (vacExt_setContent _ _ _).vacTrans (vacExt_setForm _ _ _)
        obtain ⟨new, hnew⟩ := hext.exprs
        have hFrot : F.exprs[rfJ.1.exprs.length + 4]? =
            some (.rotate rfJ.2.node (itemsLetters' r (r.vacSplit i (K.wire N)).2)) := by
          rw [hnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hrotE).1]; exact hrotE
        show (legOfCode e.2.1).1 ∈ F.below L (vacRotStep ops r (r.vacSplit i (K.wire N)).2 rfJ).2.node
        rw [hnodeE]
        have hlt := (List.getElem?_eq_some_iff.mp hFrot).1
        rw [hL']
        show (legOfCode e.2.1).1 ∈ (rfJ.1.exprs.length + 4) ::
          ((F.exprs.getD (rfJ.1.exprs.length + 4) (.cup 0)).refs.flatMap (F.below F.exprs.length))
        rw [List.getD_eq_getElem?_getD, hFrot]
        refine List.mem_cons_of_mem _ ?_
        simp only [Option.getD_some, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact below_mono F (by rw [heF] at hJlt; omega) _ _ h1
    · have h1 := markers_code_reach_len htr hcov _ e he
      rw [hbF, heF] at h1
      rw [hcO f hB]; exact h1
  intro f f' e e' he he' hf hf' hc
  have hff : f = f' := vac_codes_faces hlenF (vacFull_belowSep C hF hK hdim PL ops hrot M hbl hvac).1 hsub
    f f' e e' he he' hf hf' hc
  subst hff
  refine ⟨rfl, ?_⟩
  by_cases hD : f = r.vacFaceIdx i
  · subst hD; exact hinjD e he e' he' hc
  · by_cases hB : f = r.vacFaceIdx (r.graph.vacKb i)
    · subst hB; exact hinjB e he e' he' hc
    · have hf₃ : f < r.faces.length := by rw [hs₃, Record.vacTrack₃_length] at hf; exact hf
      obtain ⟨h3, h2⟩ := Record.vacAdd_faceOther ops C hf₃ hD hB hnode₂
      have hc' : Record.faceContent s₃ f = Record.faceContent s₂ f := by
        unfold Record.faceContent; rw [hs₃, hs₂, h3, h2]
      have hT : Record.nodeTagged Cat K s₃ = Record.nodeTagged Cat K s₂ :=
        nodeTagged_congr (by rw [hs₃, hs₂, Record.vacTrack₃_program, Record.vacTrackY₁_program])
          (by rw [hs₃, hs₂, Record.vacTrack₃_exprs, Record.vacTrackY₁_exprs])
      rw [hc', hT] at he he'
      have hf₂ : f < s₂.faces.length := by rw [hs₂, Record.vacTrackY₁_length]; exact hf₃
      exact (hR₂.codes f f e e' he he' hf₂ hf₂ hc).2

end CodesRec

end SymPlGH.Paper.Section14Record
