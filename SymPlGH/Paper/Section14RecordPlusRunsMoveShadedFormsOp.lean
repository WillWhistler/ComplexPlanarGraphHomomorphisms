module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedFormPipe
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeGather
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunsOfAt
public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedAgree
public import SymPlGH.Paper.Section14RecordMoveShadedFormsPipe
public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordRotSidesMoveShadedBigon

/-!
# The shaded bigon keeps the runs of the stored forms (Lemma 14.9(a), proof of Lemma 14.23)

At a record of the run where the shaded bigon applies, the two faces across the bigon hold contents with forms on the
scratch record, distinct nodes. On the record after the move, whose nodes have their expansions, whose rotation maps
carry the runs of the forms (`Record.rotRunsAt_holds`, its rotations reading sides of rotations) and which keeps the
runs of its diagram: the old forms of the two contents have their runs
there, lifted from the record before the move (`formRunsX_lift_shared`), no shared leaf occurring in them since none
occurs in the merged content (`Record.formAtX_sbPipe`); so the form of the merged content has the runs of its map
against its node, the codes of its map those of the gathering map, which name a new node, and of the two old maps,
which lie below disjoint lists of nodes; it has its runs (`Record.formRuns_of_formAtX`). Every other stored form is
the form of the content of a face of the record before the move, whose runs lift. Hence the record after the move
keeps the runs of its stored forms (`sbFormsPlus_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **A face away from the bigon after the move holds the content of a face of the record before it.** -/
theorem Record.sbOthers_content {r : Record} {d : ℕ} {F : List ℕ × List (List RItem) × ℕ} (hF : F ∈ r.sbOthers d) :
    ∃ i < r.faces.length, F.2.2 = Record.faceContent r i := by
  unfold Record.sbOthers at hF
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hF
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  exact ⟨i, hi', rfl⟩

/-- **The shaded bigon keeps the runs of the stored forms** (Lemma 14.9(a), proof of Lemma 14.23), when its kit has
rotations with their inverses, the catalogue keeps the letters apart, spells the listed letters with nonempty words
none of which is a colour letter, and carries its currents past words letter by letter. -/
theorem sbFormsPlus_of (hrot : ops.rotInv = true) (hinj : Cat.LettersApart)
    (hcolW : ∀ x : Letter, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hSp : Cat.LettersSpelled letters)
    (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    SbFormsPlus Cat Kt K letters decs PM ops := by
  intro laws hdim PL MC hbank Dt _ _ st r nm d facts hA hF htr hCat hNew hK hWL hOW hTs hrs hI' hcov' hP hW'
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts facts hA
  obtain ⟨-, -, hG⟩ := h.runInv hK hdim PL ops hrot MC hbank
  have hI : RunInv K r := facts.2.2.2.1
  have hFs : r.FormsSound K Kt := facts.2.2.2.2.1
  have hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p) := facts.2.2.2.2.2
  set Rf := r.sbF d ops with hRf
  have hpos : ∀ q < Rf.program.length, ¬ Record.SharedLeaf K Rf q →
      0 < ((Cat.plusProgram Rf.program).word (Cat.flatAddr Rf.program q)).length :=
    fun q hq _ => Record.flatWord_pos hSp hG.on hI'.wordsNonempty q hq
  have hE : Record.ExpOK Cat K Rf := ⟨hWL _, hOW _, hI'.typed, hcov'⟩
  have RA : Record.RotRunsAt Cat K Rf := Record.rotRunsAt_holds ⟨hE, hpos⟩ htr
    (Record.sbF_rotSides ops hrot facts.2.2.2.1 h.faceShape hrs) hnil happ
  have GA : Record.GatherRunsAt Cat K Rf := Record.gatherRunsAt_of hinj htr hE hpos hcolW
  have hFsl := ((formsSound_iff K Kt r).mp hFs).1
  -- the scratch record
  set r₀ := r.sbScratch d with hr₀
  have hon₀ : ∀ p < (r.sb d).program.length, MagicBlocks.OnWord letters ((r.sb d).program.word p) :=
    (Record.sbScratch_gstate hI hFs hK hon h.faceShape).on
  obtain ⟨h₁, h₂⟩ := h.faces_mem
  have h₁₂ := h.contents_ne
  obtain ⟨g₁, hr₁, hn₁, hm₁, -⟩ := sbScratch_faceRot r d hK hI hFs hon₀ h₁ h₂ h₁₂ 0 (by omega)
  obtain ⟨g₂, hr₂, hn₂, hm₂, -⟩ := sbScratch_faceRot r d hK hI hFs hon₀ h₁ h₂ h₁₂ 1 (by omega)
  have hc₁ : Record.faceContent r (r.sbI₁ d) = g₁.node := hn₁.symm
  have hc₂ : Record.faceContent r (r.sbI₂ d) = g₂.node := hn₂.symm
  have hne : g₁.node ≠ g₂.node := by rw [← hc₁, ← hc₂]; exact h₁₂
  have hB₀ : Record.FormsBelow r₀ := fun f hf => ⟨(hFsl f hf).1, (hFsl f hf).2.1⟩
  have hl₀ : 1 < r₀.faces.length := by simp [hr₀, Record.sbScratch]
  obtain ⟨fm, hfo, hforms, hext₀, H⟩ := Record.formAtX_sbPipe (Cat := Cat) (K := K) ops r d hl₀ hr₁.form hr₂.form hne hB₀
  -- the record after the move extends the record before it
  have hext : r.Extends Rf := by
    obtain ⟨m₁, e₁⟩ := (Record.sb_extends hI d).program
    obtain ⟨m₂, e₂⟩ := hext₀.program
    obtain ⟨n₂, f₂⟩ := hext₀.exprs
    refine ⟨⟨m₁ ++ m₂, ?_⟩, ⟨n₂, f₂⟩⟩
    show (r.sbPipe d ops).program = _
    rw [e₂, show r₀.program = (r.sb d).program from rfl, e₁, List.append_assoc]
  have hlegs : ∀ j < r.exprs.length, Rf.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hext hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  have hE₀ : ∀ e ∈ r.exprs, e.NodesBelow Rf.program.length := fun e he =>
    ENode.nodesBelow_mono hext.programLength_le e (hI.exprsBelow e he)
  have hTN := Record.mapTgtNodes_of hI hTs
  -- the runs of an old form of a content of the record before the move
  have lift : ∀ {g : BVForm} {f₀ : ℕ}, g ∈ r.forms → f₀ < r.faces.length → Record.faceContent r f₀ = g.node →
      (∀ q, Record.SharedLeaf K Rf q → ∀ p x,
        ¬ OccLetter (Cat.plusProgram Rf.program) (Record.nodeTagged Cat K Rf g.node) (Cat.flatAddr Rf.program q) p x) →
      Record.FormAtX Cat K Rf g.map g.node ∧ Record.TgtNodesAt K Rf g.node ∧
        (codesAt (Record.nodeTagged Cat K Rf g.map) 0).Nodup ∧ (g ∈ Rf.forms → Record.FormRuns Cat K Rf g) := by
    intro g f₀ hg hf₀ hc₀ hsh
    obtain ⟨hnl, hml, -⟩ := hFsl g hg
    obtain ⟨src, tgt, hln, hlm⟩ := hI.formItems g hg
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hr⟩ := hP.forms g hg f₀ hf₀ hc₀
    have hno := noOcc_shared_ext hCat hNew hK hI.growInv hP.covered hext hP.runs hf₀ (by rw [hc₀]; exact hnl)
    rw [hc₀] at hno
    have X := formRunsX_lift_shared htr hCat hNew hK hI.growInv hP.covered hext hI'.backward hE₀ hml hnl
      (fun q h1 _ => hno q h1) (fun q h1 _ => hsh q h1) hpos (formRunsX_of_formRunsE Hr)
    refine ⟨⟨⟨src, tgt, by rw [hlegs _ hml, hlm], by rw [hlegs _ hnl, hln]⟩, _, _, _, _, _, _, X⟩, ?_, ?_,
      fun hgR => ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl
        (fun _ => Iff.rfl) (codes_lift hCat hK hI.growInv hP.covered hext hml Hr.codes)
        (codesOther_of_belowSep htr hcov' hI'.belowSep hgR)⟩⟩
    · intro sa ta hl it hit
      rw [hlegs _ hnl, hln] at hl
      cases hl
      exact itemIsNode_mono hext.programLength_le (hTN g ⟨hg, f₀, hf₀, hc₀⟩ src tgt hlm it hit)
    · rw [codesAt_lift hCat hK hI.growInv hP.covered hext hml]
      exact (codesAt_nodup_iff _).mpr Hr.codes
  have noSh : ∀ {f : ℕ} {c : ℕ}, f < Rf.faces.length → Record.faceContent Rf f = c →
      ∀ q, Record.SharedLeaf K Rf q → ∀ p x,
        ¬ OccLetter (Cat.plusProgram Rf.program) (Record.nodeTagged Cat K Rf c) (Cat.flatAddr Rf.program q) p x :=
    fun hf hc q hq p x hx => hW'.sharedNoOcc q (Record.sharedLeaf_lt hq) hq p (.content _ x) ⟨hf, by rw [hc]; exact hx⟩
  -- the faces after the move
  intro fm' hfm' f hf hc
  have hfF : Rf.faces[f] ∈ Rf.faces := List.getElem_mem hf
  have hcf : Record.faceContent Rf f = Rf.faces[f].2.2 := by
    unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hf]
  rcases Record.sbF_faces_cases r d ops hfF with hM | hO
  · -- the merged content
    have hcM : Record.faceContent Rf f = fm.node := by rw [hcf, hM]; exact (formOfNode_eq_node hfo).symm
    have hfmR : fm ∈ Rf.forms := List.mem_of_find?_eq_some hfo
    have e : fm' = fm := List.inj_on_of_nodup_map hI'.formsNodup.1 hfm' hfmR (by rw [← hc, hcM])
    subst e
    obtain ⟨sh₁, sh₂, Hf⟩ := H Rf ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩ hE RA GA
      (noSh hf hc)
    obtain ⟨X₁, T₁, N₁, -⟩ := lift hm₁ h.faceShape.i₁_lt hc₁ sh₁
    obtain ⟨X₂, T₂, N₂, -⟩ := lift hm₂ h.faceShape.i₂_lt hc₂ sh₂
    obtain ⟨Xf, W, hcodes, hW, hWg⟩ := Hf X₁ X₂ T₁ T₂
    refine Record.formRuns_of_formAtX htr hcov' hI' hfm' Xf ?_
    rw [hcodes]
    have hml₁ : g₁.map < r.exprs.length := (hFsl g₁ hm₁).2.1
    have hml₂ : g₂.map < r.exprs.length := (hFsl g₂ hm₂).2.1
    have c₁ := codesAt_lift hCat hK hI.growInv hP.covered hext hml₁
    have c₂ := codesAt_lift hCat hK hI.growInv hP.covered hext hml₂
    have low : ∀ {g : BVForm}, codesAt (Record.nodeTagged Cat K Rf g.map) 0 =
        codesAt (Record.nodeTagged Cat K r g.map) 0 →
        ∀ x ∈ codesAt (Record.nodeTagged Cat K Rf g.map) 0, (legOfCode x).1 < r.exprs.length := by
      intro g hg x hx
      rw [hg, ← markers_codes] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact markers_code_lt htr hP.covered _ e he
    have hne₁₂ : g₁.map ≠ g₂.map := by
      intro heq
      exact hne (congrArg BVForm.node (List.inj_on_of_nodup_map hI.formsNodup.2 hm₁ hm₂ heq))
    have hp := (List.nodup_flatMap.mp hI.belowSep.2.1).2
    have : Std.Symm (Function.onFun List.Disjoint (r.below (r.exprs.length + 1))) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    have sep : ∀ x ∈ codesAt (Record.nodeTagged Cat K Rf g₂.map) 0,
        x ∉ codesAt (Record.nodeTagged Cat K Rf g₁.map) 0 := by
      intro x hx hx'
      rw [c₂, ← markers_codes] at hx
      rw [c₁, ← markers_codes] at hx'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e', he', he'e⟩ := List.mem_map.mp hx'
      have k₁ := markers_code_reach_len htr hP.covered g₂.map e he
      have k₂ := markers_code_reach_len htr hP.covered g₁.map e' he'
      rw [he'e] at k₂
      exact hp.forall (List.mem_map_of_mem hm₂) (List.mem_map_of_mem hm₁) (Ne.symm hne₁₂) k₁ k₂
    refine List.nodup_append.mpr ⟨hW, List.nodup_append.mpr ⟨N₂, N₁, fun a ha b hb hab => sep a ha (hab ▸ hb)⟩,
      fun a ha b hb hab => ?_⟩
    have k := hWg a ha
    have e₀ : (r.sbScratch d).exprs.length = r.exprs.length := rfl
    rcases List.mem_append.mp hb with hb | hb
    · have := low c₂ b hb; rw [← hab] at this; omega
    · have := low c₁ b hb; rw [← hab] at this; omega
  · -- a face away from the bigon
    obtain ⟨i, hi, hci⟩ := Record.sbOthers_content hO
    have hc' : Record.faceContent r i = fm'.node := by rw [← hci, ← hcf]; exact hc
    have hcl : Record.faceContent r i < r.exprs.length := by
      have hmi : r.faces[i] ∈ r.faces := List.getElem_mem hi
      obtain ⟨its, hl, -⟩ := hI.contentItems _ hmi
      have := lt_of_exprLegs_some hl
      unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hi]; exact this
    have hfmr : fm' ∈ r.forms := by
      rcases hforms fm' hfm' with h' | h'
      · exact h'
      · exfalso
        have e₀ : (r.sbScratch d).exprs.length = r.exprs.length := rfl
        rw [← hc'] at h'; omega
    exact (lift hfmr hi hc' (noSh hf hc)).2.2.2 hfm'

end SymPlGH.Paper.Section14Record
