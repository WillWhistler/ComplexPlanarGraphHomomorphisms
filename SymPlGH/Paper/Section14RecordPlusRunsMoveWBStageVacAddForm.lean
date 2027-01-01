module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddSlots
public import SymPlGH.Paper.Section14RecordPlusRunsFormShared
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The runs of the stored form of the disk after the first rotation (Theorem 14.10, proof of Lemma 14.23)

The runs of the stored form of the disk (its map `J` against its content) pass from the record before the vacuum step
to the record after the first rotation, which has the program and the expressions of the record after the step and
the content of the disk unchanged (`Record.vacAdd_formRunsX`): the expressions grow, and no leaf shared at one of the
two records occurs in the content (the old runs and the runs after the rotation keep shared leaves away).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **A leaf shared at a record with an extended program occurs in no content of an old face**, on the expansions
of an extension. -/
theorem vacAdd_noOcc_shared (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {r R : Record}
    (hI : Record.GrowInv K r) (hcov : r.Covered Cat K) (hext : r.Extends R) (hW : PlusRunInvW Cat K r)
    {f : ℕ} (hf : f < r.faces.length) (hc : Record.faceContent r f < r.exprs.length) :
    ∀ q, Record.SharedLeaf K ({ r with program := R.program } : Record) q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent r f))
        (Cat.flatAddr R.program q) p x := by
  have hb' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward
    hcov hext hc
  obtain ⟨⟨more, hmore⟩, -⟩ := hext
  have hG : Record.ProgGrow r ({ r with program := R.program } : Record) := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E₁ : Record.ExtOK Cat K r ({ r with program := R.program } : Record) := ⟨hCat, hNew, hK, hI, hcov, hG⟩
  have eR : extRen Cat r ({ r with program := R.program } : Record) = extRen Cat r R := rfl
  intro q hq p x hx
  rw [hb'] at hx
  have hql : q < R.program.length := by
    obtain ⟨⟨c, o, hco, -⟩, -⟩ := hq
    by_contra hn
    rw [List.getD_eq_default _ _ (by simp at hn ⊢; omega)] at hco; cases hco
  by_cases hlt : q < r.program.length
  · have hshr := (E₁.shared hlt).mp hq
    have ha : Cat.flatAddr R.program q = extRen Cat r R (Cat.flatAddr r.program q) := by
      rw [← eR]; exact E₁.addr hlt
    rw [ha, ← eR, occLetter_progRename E₁.ren] at hx
    exact hW.sharedNoOcc q hlt hshr p (.content f x) ⟨hf, hx⟩
  · exact (E₁.newAbsent (not_lt.mp hlt) hql _).1 p x (by rw [eR]; exact hx)

section Form

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The runs of the stored form of the disk after the first rotation.** -/
theorem Record.vacAdd_formRunsX (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hSp : Cat.LettersSpelled letters)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hP : PlusInv Cat K r) (hR₂ : PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K (r.vacTrackY₁ ops i N fm fm₂)
      (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂) fm.map)
      (Record.nodeTagged Cat K (r.vacTrackY₁ ops i N fm fm₂) fm.node) back fwd bBack bFwd NewM NewC := by
  have hS := C.stage
  have hG := hS.growInv
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  have hfi := C.site.fi_lt
  have hcf : Record.faceContent r (r.vacFaceIdx i) = fm.node := hnode.symm
  obtain ⟨hnl, hml, -⟩ := ((formsSound_iff K Kt r).mp hF).1 fm hmem
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.forms fm hmem _ hfi hcf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hSF := vacFull_stageInv C hF hK hdim PL ops hrot M hbl hvac
  have hext : r.Extends s₂ := by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := hEF
    exact ⟨⟨m1, by rw [hs₂, Record.vacTrackY₁_program]; exact h1⟩, ⟨m2, by rw [hs₂, Record.vacTrackY₁_exprs]; exact h2⟩⟩
  have hE' : ∀ e ∈ r.exprs, e.NodesBelow s₂.program.length := fun e he =>
    ENode.nodesBelow_mono hext.programLength_le e (hG.exprsBelow e he)
  have hno := vacAdd_noOcc_shared hCat hNew hK hG hP.covered hext hP.runs hfi (by rw [hcf]; exact hnl)
  rw [hcf] at hno
  have hpos : ∀ q < s₂.program.length, ¬ Record.SharedLeaf K s₂ q →
      0 < ((Cat.plusProgram s₂.program).word (Cat.flatAddr s₂.program q)).length := by
    intro q hq _
    rw [hs₂, Record.vacTrackY₁_program] at hq ⊢
    exact Record.flatWord_pos hSp hSF.programOn hSF.wordsNonempty q hq
  have hc₂ : Record.faceContent s₂ (r.vacFaceIdx i) = fm.node := by
    unfold Record.faceContent; rw [hs₂, Record.vacAdd_faceD ops C]; exact hnode.symm
  have hfi₂ : r.vacFaceIdx i < s₂.faces.length := by rw [hs₂, Record.vacTrackY₁_length]; exact hfi
  have X := formRunsX_lift_shared htr hCat hNew hK hG hP.covered hext F₂.backward hE' hml hnl
    (fun q h1 _ => hno q h1)
    (fun q h1 _ p x hx => hR₂.sharedNoOcc q (by
        obtain ⟨⟨c, o, hco, -⟩, -⟩ := h1
        by_contra hn
        rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco) h1 p (.content _ x) ⟨hfi₂, by rw [hc₂]; exact hx⟩)
    hpos (formRunsX_of_formRunsE H)
  exact ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩

end Form

end SymPlGH.Paper.Section14Record
