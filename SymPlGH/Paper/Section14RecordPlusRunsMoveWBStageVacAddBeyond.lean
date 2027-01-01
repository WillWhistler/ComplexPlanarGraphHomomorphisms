module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddItems

/-!
# The content of the face beyond after the addition, node by node (Theorem 14.10, proof of Lemma 14.23)

After the addition the face beyond holds the juxtaposition `m + 6` of the content after the first rotation with the
base vector `m` of `N`, and its expansion is the content after the first rotation beside the local tensor of the base
vector (`Record.vacAdd_beyondNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Beyond

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The content of the face beyond after the addition, node by node.** -/
theorem Record.vacAdd_beyondNodes (hF : r.FormsSound K Kt)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hE : Record.ExpOK Cat K (r.vacTrack₃ ops i N fm fm₂)) :
    ∃ (m : ℕ) (k' : Fin Pd.R.signature.coupons),
      Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)) = m + 6 ∧
      (r.vacTrack₃ ops i N fm fm₂).exprs[m + 6]? = some (.juxt (r.vacC₁ ops i N fm fm₂) m) ∧
      (r.vacTrack₃ ops i N fm fm₂).exprs[m]? = some (.fixed (ops.baseTag N) [] [r.program.length]) ∧
      r.vacC₁ ops i N fm fm₂ < m ∧
      Cat.fixed (ops.baseTag N) (legWord (r.vacTrack₃ ops i N fm fm₂).program [])
        (legWord (r.vacTrack₃ ops i N fm fm₂).program [r.program.length]) = some k' ∧
      Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
          (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i))) =
        .tensor (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) (r.vacC₁ ops i N fm fm₂))
          (Cat.wrapOcc (r.vacTrack₃ ops i N fm fm₂).program (Cat.legTag (r.vacTrack₃ ops i N fm fm₂).program m 0) k'
            (Cat.flatW (legWord (r.vacTrack₃ ops i N fm fm₂).program []))
            (Cat.flatW (legWord (r.vacTrack₃ ops i N fm fm₂).program [r.program.length]))) := by
  set R := r.vacTrack₃ ops i N fm fm₂ with hRdef
  set rf := vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂) with hrf
  set m := rf.1.exprs.length with hm
  obtain ⟨he, hp, -, -, h2⟩ := vacJuxtStep_eq ops N r.program.length rf
  have hne : r.vacFaceIdx (r.graph.vacKb i) ≠ r.vacFaceIdx i := fun h => C.site.ne h.symm
  have hcB : Record.faceContent R (r.vacFaceIdx (r.graph.vacKb i)) = m + 6 := by
    unfold Record.faceContent
    rw [Record.vacTrack₃_face ops C.site.fj_lt]
    unfold Record.vacFace₃; rw [if_neg hne, if_pos rfl]
    show (vacJuxtStep ops N r.program.length rf).2.node = _
    rw [h2]
  have hext : (vacJuxtStep ops N r.program.length rf).1.Extends (r.vacFull ops i) := by
    rw [vacFull_eq ops hfm hL hfm₂]
    unfold vacBeyondStep
    exact ((vacExt_rotStep ops r _ _).vacTrans (vacExt_setContent _ _ _)).vacTrans (vacExt_setForm _ _ _)
  obtain ⟨new, hnew⟩ := hext.exprs
  have hJ : ∀ k (hk : k < 7), R.exprs[m + k]? =
      (vacJuxtNodes ops N r.program.length m rf.1.program.length rf.2)[k]? := by
    intro k hk
    rw [Record.vacTrack₃_exprs, hnew, he, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [vacJuxtNodes, juxtNodes]; omega)]
  have j0 := hJ 0 (by omega)
  have j6 := hJ 6 (by omega)
  simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Nat.add_zero] at j0 j6
  have hc₁ : rf.2.node < m := Record.vacAdd_rotNode_lt ops hF hfm₂
  have hC₁ : r.vacC₁ ops i N fm fm₂ = rf.2.node := by
    unfold Record.vacC₁
    split_ifs with hY
    · rw [hrf]; unfold vacRotStep; rw [if_pos hY]
    · rfl
  have hm6 : m + 6 < R.exprs.length := (List.getElem?_eq_some_iff.mp j6).1
  obtain ⟨sβ, tβ, hlβ, -⟩ := hE.typed m (by omega)
  obtain ⟨s₁, t₁, hl₁, -⟩ := hE.typed rf.2.node (by omega)
  obtain ⟨k', hk', xβ⟩ := plusAt_fixed_shape j0 (hE.plusAt hlβ)
  have hj6 : R.exprs[m + 6] = .juxt rf.2.node m := (List.getElem?_eq_some_iff.mp j6).2
  have hP := PlusCatalogue.plusFrom_juxt Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hm6 hj6
    (by omega) (by omega)
  have hx₁ := hE.plusAt hl₁
  have hxβ := hE.plusAt hlβ
  unfold Record.plusAt at hx₁ hxβ
  rw [hx₁, hxβ] at hP
  simp only [Option.bind_some, Option.map_some] at hP
  refine ⟨m, k', hcB, by rw [hC₁]; exact j6, j0, by rw [hC₁]; exact hc₁, hk', ?_⟩
  rw [hcB, hC₁]
  have := nodeTagged_eq_of_plusAt (Cat := Cat) (K := K) (R := R) (j := m + 6)
    (x := .tensor (Record.nodeTagged Cat K R rf.2.node) (Cat.wrapOcc R.program (Cat.legTag R.program m 0) k'
      (Cat.flatW (legWord R.program [])) (Cat.flatW (legWord R.program [r.program.length]))))
    (by unfold Record.plusAt; rw [hP, xβ])
  exact this

end Beyond

end SymPlGH.Paper.Section14Record
