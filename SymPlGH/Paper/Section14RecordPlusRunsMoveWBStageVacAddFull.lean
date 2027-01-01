module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsRun

/-!
# The record after the vacuum step against the record after the addition (Theorem 14.10, proof of Lemma 14.23)

The record after the vacuum step has the contents of the record after the addition, except in the face beyond,
which holds the rotation of the juxtaposition by the letters of `Y₂` (`Record.vacAdd_fullContent`); its expressions
are those after the addition, so the nodes below a content are the same in both records (`below_congr_vac`). The
target items of the new contents of the disk and of the face beyond are the old ones and one more item, the dual of
`M` resp. `M` (`Record.vacAdd_legsD`, `Record.vacAdd_legsB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem below_congr_vac {r r' : Record} (h : r.exprs = r'.exprs) : r.below = r'.below := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih => funext i; simp only [Record.below, h, ih]

section Full

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The contents of the record after the vacuum step**: those after the addition, away from the face beyond. -/
theorem Record.vacAdd_fullContent
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    (∀ f, f ≠ r.vacFaceIdx (r.graph.vacKb i) →
      Record.faceContent (r.vacFull ops i) f = Record.faceContent (r.vacTrack₃ ops i N fm fm₂) f) ∧
    Record.faceContent (r.vacFull ops i) (r.vacFaceIdx (r.graph.vacKb i)) =
      (vacRotStep ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
        (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂)))).2.node := by
  set rf := vacRotStep ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
    (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂))) with hrf
  have hfF : (r.vacFull ops i).faces = rf.1.faces.modify (r.vacFaceIdx (r.graph.vacKb i))
      (fun f => (f.1, f.2.1, rf.2.node)) := by
    rw [vacFull_eq ops hfm hL hfm₂]; rfl
  have hrf1 : rf.1.faces = (r.vacDiskRec ops i N fm).faces := by
    rw [hrf, vacRotStep_faces, vacJuxtStep_faces, vacRotStep_faces]
  have h₂ := (vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))).2.2
  obtain ⟨hlen₁, hparts, -⟩ := vac_readings C (K.wire N)
  have hl : rf.1.faces.length = r.faces.length := by
    rw [hrf1]; show (vacDiskStep _ _ _ _ _ _).faces.length = _; rw [h₂, List.length_modify, hlen₁]
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases hfl : f < r.faces.length
    · unfold Record.faceContent
      rw [hfF, getD_modify_lt _ _ _ _ _ (by rw [hl]; exact hfl), if_neg (Ne.symm hf), hrf1,
        Record.vacTrack₃_face ops hfl]
      show ((vacDiskStep _ _ _ _ _ _).faces.getD f _).2.2 = _
      rw [h₂, getD_modify_lt _ _ _ _ _ (by rw [hlen₁]; exact hfl)]
      unfold Record.vacFace₃
      by_cases hD : f = r.vacFaceIdx i
      · subst hD; simp; rfl
      · rw [if_neg (Ne.symm hD), if_neg hD, if_neg hf, (hparts f).2.1]
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by rw [hfF, List.length_modify, hl]; omega),
        List.getD_eq_default _ _ (by rw [Record.vacTrack₃_length]; omega)]
  · unfold Record.faceContent
    rw [hfF, getD_modify_lt _ _ _ _ _ (by rw [hl]; exact hfj), if_pos rfl]

include C in
/-- **The target items of the new content of the disk**: the old ones and the dual of `M`. -/
theorem Record.vacAdd_legsD (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    ∀ t, (r.vacTrack₃ ops i N fm fm₂).exprLegs K (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)) =
        some ([], t) →
      ∃ t₀, (r.vacTrackY₁ ops i N fm fm₂).exprLegs K (Record.faceContent (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx i)) =
        some ([], t₀) ∧ t = t₀ ++ [Item.node (r.vacTrees i (K.wire N)).program.length false] := by
  have hS := C.stage
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hA, O₂, -, -, -, -, -, -, -, -, -, -, its, hits, -, hdV, -⟩ :=
    vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, extR, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have ext₂' := vacFull_ext_disk ops hfm hL
  have hdF : (r.vacFull ops i).exprLegs K (vacDiskNode r.exprs.length fm.right) =
      some ([], its.flatten ++ [Item.node (r.vacTrees i (K.wire N)).program.length false]) := by
    rw [exprLegs_extend hK ext₂' O₂.backward O₂.below (itemsOn_of_wellTyped O₂.typed) _ hA.node_new.2]
    exact hdV
  have hcF : (r.vacFull ops i).exprLegs K fm.node = some ([], its.flatten) := by
    rw [exprLegs_extend hK extR hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ (hF.1 fm hmem).1]
    exact hits
  have hc₂ : Record.faceContent (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx i) = fm.node := by
    unfold Record.faceContent; rw [Record.vacAdd_faceD ops C]; exact hnode.symm
  have hL₂ : ∀ j, (r.vacTrackY₁ ops i N fm fm₂).exprLegs K j = (r.vacFull ops i).exprLegs K j := by
    intro j; unfold Record.exprLegs; rw [Record.vacTrackY₁_program, Record.vacTrackY₁_exprs]
  have hL₃ : ∀ j, (r.vacTrack₃ ops i N fm fm₂).exprLegs K j = (r.vacFull ops i).exprLegs K j := by
    intro j; unfold Record.exprLegs; rw [Record.vacTrack₃_program, Record.vacTrack₃_exprs]
  intro t ht
  rw [hL₃, Record.vacAdd_contentD ops C hfm, hdF] at ht
  refine ⟨its.flatten, by rw [hc₂, hL₂, hcF], ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at ht
  exact ht.symm

include C in
/-- **The target items of the new content of the face beyond**: the old ones and `M`. -/
theorem Record.vacAdd_legsB (hF : r.FormsSound K Kt)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hE₃ : Record.ExpOK Cat K (r.vacTrack₃ ops i N fm fm₂)) :
    ∀ t, (r.vacTrack₃ ops i N fm fm₂).exprLegs K
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i))) = some ([], t) →
      ∃ t₀, (r.vacTrackY₁ ops i N fm fm₂).exprLegs K
          (Record.faceContent (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i))) = some ([], t₀) ∧
        t = t₀ ++ [Item.node r.program.length false] := by
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨m, k', hcB, j6, j0, hc₁, -, -⟩ := Record.vacAdd_beyondNodes ops C hF hfm hL hfm₂ hE₃
  have hc₂B : Record.faceContent (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)) =
      r.vacC₁ ops i N fm fm₂ := by
    unfold Record.faceContent; rw [Record.vacTrackY₁_face ops C.site.fj_lt hnode₂, if_pos rfl]
  have hm6 : m + 6 < s₃.exprs.length := (List.getElem?_eq_some_iff.mp j6).1
  have hm0 : m < s₃.exprs.length := by omega
  have e6 : s₃.exprs[m + 6] = .juxt (r.vacC₁ ops i N fm fm₂) m := (List.getElem?_eq_some_iff.mp j6).2
  have e0 : s₃.exprs[m] = .fixed (ops.baseTag N) [] [r.program.length] := (List.getElem?_eq_some_iff.mp j0).2
  have hLm : s₃.exprLegs K m = some ([], [Item.node r.program.length false]) := by
    rw [exprLegs_at K s₃ hm0, e0]; rfl
  intro t ht
  rw [hcB, exprLegs_at K s₃ hm6, e6] at ht
  simp only [ENode.legs, if_pos (show r.vacC₁ ops i N fm fm₂ < m + 6 by omega),
    if_pos (show m < m + 6 by omega), hLm, Option.map_some] at ht
  rw [Record.vacAdd_exprLegs₃ ops] at ht
  rcases hx : (r.vacTrackY₁ ops i N fm fm₂).exprLegs K (r.vacC₁ ops i N fm fm₂) with _ | ⟨s₀, t₀⟩
  · rw [hx] at ht; cases ht
  · rw [hx] at ht
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨hs, rfl⟩ := ht
    simp only [List.append_eq_nil_iff, and_true] at hs
    refine ⟨t₀, by rw [hc₂B, hx, hs], rfl⟩

end Full

end SymPlGH.Paper.Section14Record
