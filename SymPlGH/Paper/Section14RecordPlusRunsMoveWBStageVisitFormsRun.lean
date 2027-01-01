module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePlusCover
public import SymPlGH.Paper.Section14RecordPlusRunsFormShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunsOfAt

/-!
# The visit keeps the runs of the stored forms (proof of Lemma 14.23, the stored forms)

On the record after the visit of the unshaded bigon (Theorem 14.10, `The diagram`), whose nodes have their expansions
and whose rotation maps carry the runs of the forms (`Record.rotRunsAt_holds`), the form of the content of every face
is reached by a stage from the form of the same content before the visit (`WBVisitKeys.visitPipe_formStages`); the
old form has its runs there, lifted from the record before the visit (`formRunsX_lift_shared`), and the stage carries
them to the new form with the same codes. So the record after the visit keeps the runs of its stored forms
(`WBVisitKeys.visitRecord_formsRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-- **The visit keeps the runs of the stored forms** (see the head of the file). -/
theorem visitRecord_formsRun
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hS : StageInv K letters r) (hTs : ExprsTgtShape r.exprs) (hF : r.FormsSound K Kt) (hP : PlusInv Cat K r)
    (hSR : StageInv K letters (V.visitRecord r ops)) (hcovR : (V.visitRecord r ops).Covered Cat K)
    (hWR : PlusRunInvW Cat K (V.visitRecord r ops)) (hrsR : (V.visitRecord r ops).RotSides) :
    Record.FormsRun Cat K (V.visitRecord r ops) := by
  set R := V.visitRecord r ops with hR
  have hRp : V.visitPipe r ops r.faces.length = R := rfl
  obtain ⟨i1, -, -, i4, -, i6, -⟩ := visitPipe_formStages (Cat := Cat) ops (V := V) hS hF r.faces.length le_rfl
  rw [hRp] at i1 i4 i6
  have hext : r.Extends R := (show r.Extends (V.visitBase r) from ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩).trans_mg i4
  have hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length :=
    fun q hq _ => Record.flatWord_pos hSp hSR.programOn hSR.wordsNonempty q hq
  have hE : Record.ExpOK Cat K R := ⟨hWL _, hOW _, hSR.typed, hcovR⟩
  have RA : Record.RotRunsAt Cat K R := Record.rotRunsAt_holds ⟨hE, hpos⟩ htr hrsR hnil happ
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  have hlegs : ∀ j < r.exprs.length, R.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) j hj
  have hE₀ : ∀ e ∈ r.exprs, e.NodesBelow R.program.length := fun e he =>
    ENode.nodesBelow_mono hext.programLength_le e (hS.exprsBelow e he)
  have hTN := Record.mapTgtNodes_of_stage hS hTs
  -- the runs of an old form of a content of the record before the visit
  have lift : ∀ {g : BVForm} {f₀ : ℕ}, g ∈ r.forms → f₀ < r.faces.length → Record.faceContent r f₀ = g.node →
      (∀ q, Record.SharedLeaf K R q → ∀ p x,
        ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R g.node) (Cat.flatAddr R.program q) p x) →
      Record.FormAtX Cat K R g.map g.node ∧ Record.TgtNodesAt K R g.node ∧
        (codesAt (Record.nodeTagged Cat K R g.map) 0).Nodup := by
    intro g f₀ hg hf₀ hc₀ hsh
    obtain ⟨hnl, hml, -⟩ := hFsl g hg
    obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems g hg
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hr⟩ := hP.forms g hg f₀ hf₀ hc₀
    have hno := noOcc_shared_ext hCat hNew hK hS.growInv hP.covered hext hP.runs hf₀ (by rw [hc₀]; exact hnl)
    rw [hc₀] at hno
    have X := formRunsX_lift_shared htr hCat hNew hK hS.growInv hP.covered hext hSR.backward hE₀ hml hnl
      (fun q h1 _ => hno q h1) (fun q h1 _ => hsh q h1) hpos (formRunsX_of_formRunsE Hr)
    refine ⟨⟨⟨src, tgt, by rw [hlegs _ hml, hlm], by rw [hlegs _ hnl, hln]⟩, _, _, _, _, _, _, X⟩, ?_, ?_⟩
    · intro sa ta hl it hit
      rw [hlegs _ hnl, hln] at hl
      cases hl
      exact itemIsNode_mono hext.programLength_le (hTN g ⟨hg, f₀, hf₀, hc₀⟩ src tgt hlm it hit)
    · rw [codesAt_lift hCat hK hS.growInv hP.covered hext hml]
      exact (codesAt_nodup_iff _).mpr Hr.codes
  -- the faces after the visit
  intro fm' hfm' f hf hc
  have hfr : f < r.faces.length := by rw [← i1]; exact hf
  obtain ⟨fm, f', h1, h2, -, h4⟩ := i6 f hfr
  have hnode' : f'.node = R.contentOf f := formOfNode_node h2
  have hf'R : f' ∈ R.forms := List.mem_of_find?_eq_some h2
  have e : fm' = f' := List.inj_on_of_nodup_map hSR.formsNodup.1 hfm' hf'R (by
    show fm'.node = f'.node
    rw [hnode', ← hc]; rfl)
  subst e
  have noSh : ∀ q, Record.SharedLeaf K R q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R fm'.node) (Cat.flatAddr R.program q) p x :=
    fun q hq p x hx => hWR.sharedNoOcc q (Record.sharedLeaf_lt hq) hq p (.content _ x) ⟨hf, by rw [hc]; exact hx⟩
  obtain ⟨n₁, x₁⟩ := h4 R (Record.extends_refl_mg R) hE RA
  have hfm : fm ∈ r.forms := List.mem_of_find?_eq_some h1
  have hc₀ : Record.faceContent r f = fm.node := (formOfNode_node h1).symm
  obtain ⟨X₀, T₀, N₀⟩ := lift hfm hfr hc₀ (n₁ noSh)
  obtain ⟨Xf, -, hcodes⟩ := x₁ X₀ T₀ noSh
  obtain ⟨-, back, fwd, bBack, bFwd, NewM, NewC, X⟩ := Xf
  have hnd : (codesAt (Record.nodeTagged Cat K R fm'.map) 0).Nodup := by rw [hcodes]; exact N₀
  exact ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    (markers_inj_of_codes_nodup hnd) (codesOther_of_belowSep htr hcovR hSR.belowSep hfm')⟩

end WBVisitKeys

end SymPlGH.Paper.Section14Record
