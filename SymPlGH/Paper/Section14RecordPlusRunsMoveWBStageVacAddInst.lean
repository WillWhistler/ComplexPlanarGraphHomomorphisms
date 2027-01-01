module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddContent

/-!
# The addition of the vacuum step as a crossing added with a wire (Theorem 14.10, proof of Lemma 14.23)

From the record after the first rotation to the record after the addition, the vacuum step adds the crossing `kM` by
the letter `M`, its near side read last in the disk and its far side read last in the face beyond; the new content of
the disk corresponds to the old one through the runs of its stored form, and the new content of the face beyond is
the old one beside the base vector of `N` (`Record.vacAdd_addShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Inst

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The addition of the vacuum step is a crossing added with a wire.** -/
theorem Record.vacAdd_addShape (hF : r.FormsSound K Kt)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (hM1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K (r.vacTrackY₁ ops i N fm fm₂) (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂) fm.map)
      (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂) fm.node) back fwd bBack bFwd NewM NewC)
    {B T : CExpr Pd.R.signature} {wI : ℕ × Bool}
    (hD : Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)) =
      .comp B (.comp T (.tensor (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) fm.map) (.identity wI))))
    (hwI : (portWordAt (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) wI).length = 1)
    {Bx : CExpr Pd.R.signature} {oN cN : ℕ → ℕ}
    (hB : Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
        (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i))) =
      .tensor (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) (r.vacC₁ ops i N fm fm₂)) Bx)
    (hBx : GatherShape (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) Bx 0 1 oN cN) :
    Record.AddShape Cat K (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)
      (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) r.program.length
      (fun x => back (unshiftL (leafCount (.comp B T : CExpr Pd.R.signature)) x))
      (fun y => shiftL (leafCount (.comp B T : CExpr Pd.R.signature)) (fwd y)) id id
      (newMid (.comp B T) (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂) fm.map) NewM) NewC
      (fun x => leafCount (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂)
        (Record.faceContent (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)))) ≤ x.1) (fun _ => False)
      (leafCount (.comp B T : CExpr Pd.R.signature) +
        leafCount (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂) fm.map), 0)
      (shiftL (leafCount (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂)
        (Record.faceContent (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i))))) (tgtLetter
          (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) Bx 0))
      (Record.legsAgree Cat K (r.vacTrackY₁ ops i N fm fm₂)) Eq := by
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  have hp : s₃.program = s₂.program := by rw [hs₃, hs₂, Record.vacTrack₃_program, Record.vacTrackY₁_program]
  have he : s₃.exprs = s₂.exprs := by rw [hs₃, hs₂, Record.vacTrack₃_exprs, Record.vacTrackY₁_exprs]
  have hT : Record.nodeTagged Cat K s₃ = Record.nodeTagged Cat K s₂ := nodeTagged_congr hp he
  have hW : Cat.plusProgram s₃.program = Cat.plusProgram s₂.program := by rw [hp]
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  have hc₂D : Record.faceContent s₂ (r.vacFaceIdx i) = fm.node := by
    unfold Record.faceContent; rw [hs₂, Record.vacAdd_faceD ops C]; exact hnode.symm
  have hc₂B : Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)) = r.vacC₁ ops i N fm fm₂ := by
    unfold Record.faceContent; rw [hs₂, Record.vacTrackY₁_face ops hfj hnode₂, if_pos rfl]
  have hlen₂ : s₂.faces.length = r.faces.length := Record.vacTrackY₁_length ops
  have hlen₃ : s₃.faces.length = r.faces.length := Record.vacTrack₃_length ops
  have hM1' : Record.itemLen Cat s₃ r.program.length = 1 := by
    rw [hs₃, Record.vacAdd_itemLen₃]; exact hM1
  -- the content of the disk
  have hI : runTgt (Cat.plusProgram s₂.program) (CExpr.identity (S := Pd.R.signature) wI)
      (leafCount (.comp B T : CExpr Pd.R.signature) + leafCount (Record.nodeTagged Cat K s₂ fm.map)) =
      [((leafCount (.comp B T : CExpr Pd.R.signature) + leafCount (Record.nodeTagged Cat K s₂ fm.map), 0), false)] := by
    rw [← hW]; exact runTgt_identity_one hwI _
  have locD := localAdd_disk (B := B) (T := T) X.mapRunsX_add hI
  -- the content of the face beyond
  have hBx' : runTgt (Cat.plusProgram s₂.program) Bx
      (leafCount (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i))))) =
      [(shiftL (leafCount (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))))
          (tgtLetter (Cat.plusProgram s₃.program) Bx 0), ((runTgt (Cat.plusProgram s₃.program) Bx 0).getD 0 ((0, 0), false)).2)] := by
    rw [runTgt_offset, ← hW]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hBx.tgtLen
    simp [ha, tgtLetter, shiftLB]
  have locB := localAdd_tensor (W := Cat.plusProgram s₂.program)
    (X := Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))) (B := Bx) hBx'
  refine
    { prog := hp
      exprs := he
      len := by rw [hlen₃, hlen₂]
      fD_lt := by rw [hlen₂]; exact hfi
      fB_lt := by rw [hlen₂]; exact hfj
      ne := C.site.ne
      tag := fun f hD hBf => by
        rw [hT]; congr 1
        unfold Record.faceContent
        by_cases hf : f < r.faces.length
        · obtain ⟨h3, h2⟩ := Record.vacAdd_faceOther ops C hf hD hBf hnode₂
          rw [h3, h2]
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      slots := fun f hD hBf => Record.vacAdd_slotsOther ops C hD hBf hnode₂
      slotsD := Record.vacAdd_slotsD ops C hM1
      slotsB := Record.vacAdd_slotsB ops C hM1 hmem₂ hnode₂
      tgtSlots := fun f hf => by
        obtain ⟨t, ht, hw⟩ := F₂.words f hf
        exact length_runTgt_of_words (hWL _) (hOW _) F₂.typed F₂.covered ht hw
      locD := by
        rw [hc₂D, hD, hT]
        exact locD
      locB := by
        rw [hB, hT, ← hc₂B]
        exact locB
      ceLegs := fun c c' h => by
        rcases h with h | h
        · exact h
        · subst h; exact ⟨rfl, rfl, rfl⟩
      kept := fun κ hκ => Record.vacAdd_kept ops r i N fm fm₂ hκ
      crossM := Record.vacAdd_crossM ops r i N fm fm₂
      freshC := Record.vacAdd_freshC ops r i N fm fm₂
      freshR := Record.vacAdd_freshR ops r i N fm fm₂
      freshR' := Record.vacAdd_freshR' ops r i N fm fm₂
      slotFresh := fun f hf => Record.vacAdd_slotFresh ops C hmem₂ hnode₂ f hf
      lenM := hM1' }

end Inst

end SymPlGH.Paper.Section14Record
