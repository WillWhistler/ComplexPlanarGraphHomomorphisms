module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRun
public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcEnds

/-!
# The aligned form of the bigon after the move for one term (Lemma 14.11, proof of Lemma 14.23)

The record of the aligned form of the bigon (`Record.leafAligned`) is extended by the record after the move for one
term (`leafAligned_extends_wlpStep`). On the record after the move with one face reading every node
(`Record.readAll`) the aligned form has the runs of its map against its node, and its source letters end as the
letters of their markers say (`Record.wlpAligned_formAtX_readAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record of the aligned form of the bigon is extended by the record after the move.** -/
theorem leafAligned_extends_wlpStep (ops : KitFormOps K Kt' letters bk Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    {r R : Record} {d : ℕ} (h : wlpStep ops (leafEmission ops cT dT) r d = some R) :
    r.Extends (r.leafAligned ops d).1 ∧ (r.leafAligned ops d).1.Extends R := by
  have hA : r.Extends (r.leafAligned ops d).1 :=
    let w := wlpRotStep_ext ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair); ⟨w.1, w.2⟩
  have hE := emitStep_extends ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  have hL : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.Extends
      (r.leafRun ops cT d).1 :=
    let w := wlpRotStep_ext ops _ _ _; ⟨w.1, w.2⟩
  have hAL := hE.trans_mg hL
  obtain ⟨mL, hmL⟩ := (hA.trans_mg hAL).program
  obtain ⟨eL, heL⟩ := (hA.trans_mg hAL).exprs
  obtain ⟨U, new, hRp, hRe, -, -⟩ := wlpStep_formsShape h
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := wlpContent_ext ops (leafEmission ops cT dT) r d U new
  refine ⟨hA, hAL.trans_mg ⟨⟨mp, ?_⟩, ⟨me, ?_⟩⟩⟩
  · rw [hRp, hmp]
    show r.program ++ ((r.leafRun ops cT d).1.program.drop r.program.length) ++ mp = _
    rw [hmL, List.drop_left]
  · rw [hRe, hme]
    show r.exprs ++ ((r.leafRun ops cT d).1.exprs.drop r.exprs.length) ++ me = _
    rw [heL, List.drop_left]

/-- **The aligned form of the bigon on the record after the move reading every node** (see the head of the file),
for a catalogue whose transports carry no colour, whose letters are apart, listed, old and spelled, when the inverse
transports of the rotations compose. -/
theorem Record.wlpAligned_formAtX_readAll (ops : KitFormOps K Kt' letters bk Gen) (cT : ℕ → ℕ)
    (dT : Bool → ℕ → ℕ) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hinv : ops.rotInv = true) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hcov' : Record.Covered Cat K r') :
    Record.FormAtX Cat K r'.readAll (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K r'.readAll (r.leafAligned ops d).2.map := by
  have hS := H.stage
  have hF := H.sound
  have hS' := H.stage'
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  obtain ⟨R, hstep, hR'⟩ := Option.map_eq_some_iff.mp H.step
  have hrsR : R.RotSides := wlpStep_rotSides ops hinv cT dT hS H.shape.faces H.rotSides hstep
  obtain ⟨hrA, hAR⟩ := leafAligned_extends_wlpStep ops cT dT hstep
  subst hR'
  have hARd : (r.leafAligned ops d).1.Extends (wlpDead r d R) := ⟨hAR.program, hAR.exprs⟩
  have hAR' : (r.leafAligned ops d).1.Extends (wlpDead r d R).readAll := Record.extends_readAll hARd
  have hext' : r.Extends (wlpDead r d R) := hrA.trans_mg hARd
  have hFl := H.shape.faces
  obtain ⟨fmB, hfoB, hnB⟩ := Record.formOfNode_of_hasForm (s := r) (c := (r.faceWith d).2.2)
    (((formsSound_iff K Kt r).mp hF).2 _ hFl.bigon.1)
  have eB : r.bigonForm d = fmB := by
    show (r.forms.find? _).getD _ = fmB
    unfold Record.formOfNode at hfoB; rw [hfoB]; rfl
  have hmB : r.bigonForm d ∈ r.forms := by rw [eB]; exact List.mem_of_find?_eq_some hfoB
  have hcB : Record.faceContent r (r.wlpBigonIdx d) = (r.bigonForm d).node := by
    unfold Record.faceContent; rw [hFl.bigonIdx_eq, eB, hnB]
  have hbB : (r.bigonForm d).map < r.exprs.length ∧ (r.bigonForm d).node < r.exprs.length :=
    ⟨(hFsl _ hmB).2.1, (hFsl _ hmB).1⟩
  have hE₀ : Record.ExpOK Cat K (wlpDead r d R).readAll := ⟨hWL _, hOW _, hS'.typed, hcov'⟩
  have hposR : ∀ q < (wlpDead r d R).program.length,
      0 < ((Cat.plusProgram (wlpDead r d R).program).word (Cat.flatAddr (wlpDead r d R).program q)).length :=
    Record.flatWord_pos hSp hS'.programOn hS'.wordsNonempty
  have hX₀ : Record.ExpOKP Cat K (wlpDead r d R).readAll := ⟨hE₀, fun q hq _ => hposR q hq⟩
  have RA : Record.RotRunsAt Cat K (wlpDead r d R).readAll := Record.rotRunsAt_holds hX₀ htr hrsR hnil happ
  have hE' : ∀ e ∈ r.exprs, e.NodesBelow (wlpDead r d R).program.length := fun e he =>
    ENode.nodesBelow_mono hext'.programLength_le e (hS.exprsBelow e he)
  obtain ⟨XB, TB, -, -⟩ := Record.faceForm_formAtX_readAll htr hCat hNew hK hS hF H.tgtShape hP hext'
    hS'.backward hE' hposR hmB hFl.bigonIdx_lt hcB
  have X := (Record.leafAligned_formAtX (Cat := Cat) ops r d hbB hAR' hE₀ RA XB TB
    (Record.readAll_noShOcc _ _)).1
  exact ⟨X, Record.formSrcEnds_of_formAtX hinj htr hE₀ X⟩

/-- The expansions of the nodes depend only on the program and the expressions. -/
theorem nodeTagged_congr_pe {R R' : Record} (hp : R.program = R'.program) (he : R.exprs = R'.exprs) :
    Record.nodeTagged Cat K R = Record.nodeTagged Cat K R' := by
  funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]

/-- **The codes of the aligned map of the bigon** at a record with the program and the expressions after the move:
distinct, of nodes below the record of the alignment, and none the code of a marker of an old content other than
the bigon, or of the rotated content of the face beyond. -/
theorem Record.leafAligned_codes (ops : KitFormOps K Kt' letters bk Gen) (cT : ℕ → ℕ)
    (dT : Bool → ℕ → ℕ) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hinv : ops.rotInv = true) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r r' R : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hcov' : Record.Covered Cat K r')
    (hRp : R.program = r'.program) (hRe : R.exprs = r'.exprs) :
    (∀ e ∈ markers (Record.nodeTagged Cat K R (r.leafAligned ops d).2.map),
        ∀ e' ∈ markers (Record.nodeTagged Cat K R (r.leafAligned ops d).2.map), e.2.1 = e'.2.1 → e = e') ∧
      (∀ e ∈ markers (Record.nodeTagged Cat K R (r.leafAligned ops d).2.map), ∀ f < r.faces.length,
        Record.faceContent r f ≠ (r.bigonForm d).node →
        ∀ e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent r f)), e.2.1 ≠ e'.2.1) ∧
      (∀ e ∈ markers (Record.nodeTagged Cat K R (r.leafAligned ops d).2.map),
        ∀ e' ∈ markers (Record.nodeTagged Cat K R (r.wlpPreNode ops cT dT d)), e.2.1 ≠ e'.2.1) ∧
      (∀ e ∈ markers (Record.nodeTagged Cat K R (r.leafAligned ops d).2.map),
        (legOfCode e.2.1).1 < (r.leafAligned ops d).1.exprs.length) := by
  have hS := H.stage
  have hF := H.sound
  have hS' := H.stage'
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  obtain ⟨R₁, hstep, hR'⟩ := Option.map_eq_some_iff.mp H.step
  have hrsR : R₁.RotSides := wlpStep_rotSides ops hinv cT dT hS H.shape.faces H.rotSides hstep
  obtain ⟨hrA, hAR⟩ := leafAligned_extends_wlpStep ops cT dT hstep
  obtain ⟨U, new, hRp₁, hRe₁, -, -⟩ := wlpStep_formsShape hstep
  subst hR'
  have eN : Record.nodeTagged Cat K R = Record.nodeTagged Cat K (wlpDead r d R₁).readAll :=
    nodeTagged_congr_pe hRp hRe
  rw [eN]
  set R₀ := (wlpDead r d R₁).readAll with hR₀
  have hARd : (r.leafAligned ops d).1.Extends (wlpDead r d R₁) := ⟨hAR.program, hAR.exprs⟩
  have hAR' : (r.leafAligned ops d).1.Extends R₀ := Record.extends_readAll hARd
  have hext' : r.Extends (wlpDead r d R₁) := hrA.trans_mg hARd
  have hext₀ : r.Extends R₀ := Record.extends_readAll hext'
  have hFl := H.shape.faces
  obtain ⟨fmB, hfoB, hnB⟩ := Record.formOfNode_of_hasForm (s := r) (c := (r.faceWith d).2.2)
    (((formsSound_iff K Kt r).mp hF).2 _ hFl.bigon.1)
  have eB : r.bigonForm d = fmB := by
    show (r.forms.find? _).getD _ = fmB
    unfold Record.formOfNode at hfoB; rw [hfoB]; rfl
  have hmB : r.bigonForm d ∈ r.forms := by rw [eB]; exact List.mem_of_find?_eq_some hfoB
  have hcB : Record.faceContent r (r.wlpBigonIdx d) = (r.bigonForm d).node := by
    unfold Record.faceContent; rw [hFl.bigonIdx_eq, eB, hnB]
  have hbB : (r.bigonForm d).map < r.exprs.length ∧ (r.bigonForm d).node < r.exprs.length :=
    ⟨(hFsl _ hmB).2.1, (hFsl _ hmB).1⟩
  have hE₀ : Record.ExpOK Cat K R₀ := ⟨hWL _, hOW _, hS'.typed, hcov'⟩
  have hposR : ∀ q < (wlpDead r d R₁).program.length,
      0 < ((Cat.plusProgram (wlpDead r d R₁).program).word (Cat.flatAddr (wlpDead r d R₁).program q)).length :=
    Record.flatWord_pos hSp hS'.programOn hS'.wordsNonempty
  have hX₀ : Record.ExpOKP Cat K R₀ := ⟨hE₀, fun q hq _ => hposR q hq⟩
  have RA : Record.RotRunsAt Cat K R₀ := Record.rotRunsAt_holds hX₀ htr hrsR hnil happ
  have hE' : ∀ e ∈ r.exprs, e.NodesBelow (wlpDead r d R₁).program.length := fun e he =>
    ENode.nodesBelow_mono hext'.programLength_le e (hS.exprsBelow e he)
  obtain ⟨XB, TB, -, cB⟩ := Record.faceForm_formAtX_readAll htr hCat hNew hK hS hF H.tgtShape hP hext'
    hS'.backward hE' hposR hmB hFl.bigonIdx_lt hcB
  obtain ⟨-, -, W, cA, nW, lW⟩ := Record.leafAligned_formAtX (Cat := Cat) ops r d hbB hAR' hE₀ RA XB TB
    (Record.readAll_noShOcc _ _)
  obtain ⟨b, fw, bb, bf, nm, nc, HB⟩ := hP.forms _ hmB _ hFl.bigonIdx_lt hcB
  have hle := hrA.length_le
  -- the codes of the aligned map
  set J := Record.nodeTagged Cat K R₀ (r.leafAligned ops d).2.map with hJ
  have hcJ : codesAt J 0 = W ++ codesAt (Record.nodeTagged Cat K r (r.bigonForm d).map) 0 := by rw [cA, cB]
  have lowB : ∀ y ∈ codesAt (Record.nodeTagged Cat K r (r.bigonForm d).map) 0, (legOfCode y).1 < r.exprs.length := by
    intro y hy
    rw [← markers_codes] at hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact markers_code_lt htr hP.covered _ e he
  have codeJ : ∀ e ∈ markers J, e.2.1 ∈ W ∨ ∃ e₀ ∈ markers (Record.nodeTagged Cat K r (r.bigonForm d).map),
      e₀.2.1 = e.2.1 := by
    intro e he
    have hy : e.2.1 ∈ codesAt J 0 := by rw [← markers_codes]; exact List.mem_map_of_mem he
    rw [hcJ] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact .inl hy
    · rw [← markers_codes] at hy
      obtain ⟨e₀, he₀, h⟩ := List.mem_map.mp hy
      exact .inr ⟨e₀, he₀, h⟩
  -- the codes of the old contents other than the bigon
  have hOld : ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e ∈ markers J, ∀ y ∈ codesAt (Record.nodeTagged Cat K R₀ (Record.faceContent r f)) 0, e.2.1 ≠ y := by
    intro f hf hne e he y hy hey
    have hcl : Record.faceContent r f < r.exprs.length := by
      obtain ⟨g, hg, hgc⟩ : ∃ g ∈ r.faces, g.2.2 = Record.faceContent r f := by
        refine ⟨r.faces[f], List.getElem_mem hf, ?_⟩
        unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hf]
      obtain ⟨fm, hfm, hfmn⟩ := ((formsSound_iff K Kt r).mp hF).2 g hg
      rw [← hgc, ← hfmn]; exact (hFsl fm hfm).1
    rw [codesAt_lift hCat hK hS.growInv hP.covered hext₀ hcl, ← markers_codes] at hy
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy
    rcases codeJ e he with hW | ⟨e₀, he₀, h₀⟩
    · have := (lW _ hW).1; have := markers_code_lt htr hP.covered _ e' he'; rw [hey] at *; omega
    · exact HB.codesOther e₀ he₀ f hf hne e' he' (by rw [h₀]; exact hey)
  refine ⟨?_, fun e he f hf hne e' he' => ?_, fun e he e' he' => ?_, fun e he => ?_⟩
  · -- distinct codes
    refine (codesAt_nodup_iff _).mp ?_
    rw [hcJ]
    refine List.nodup_append.mpr ⟨nW, (codesAt_nodup_iff _).mpr HB.codes, fun a ha c hc hac => ?_⟩
    have := (lW a ha).1; have := lowB c hc; rw [hac] at *; omega
  · exact hOld f hf hne e he e'.2.1 (by rw [← markers_codes]; exact List.mem_map_of_mem he')
  · -- the rotated content of the face beyond
    have hiY := hFl.beyondIdx_lt
    obtain ⟨fmY, hfoY, hnY⟩ := Record.formOfNode_of_hasForm (s := r) (c := (r.faceWith (r.graph.leafKi d)).2.2)
      (((formsSound_iff K Kt r).mp hF).2 _ hFl.beyond.1)
    have eY : r.wlpFormBeyond d = fmY := by
      show (r.forms.find? _).getD _ = fmY
      unfold Record.formOfNode at hfoY; rw [hfoY]; rfl
    have hmY : r.wlpFormBeyond d ∈ r.forms := by rw [eY]; exact List.mem_of_find?_eq_some hfoY
    have hcY : Record.faceContent r (r.wlpBeyondIdx d) = (r.wlpFormBeyond d).node := by
      unfold Record.faceContent; rw [hFl.beyondIdx_eq, eY, hnY]
    have hneY : Record.faceContent r (r.wlpBeyondIdx d) ≠ (r.bigonForm d).node := by
      intro h
      apply hFl.bigonIdx_ne
      have hcont : ∀ j (hj : j < r.faces.length), Record.faceContent r j = (r.faces[j]'hj).2.2 := fun j hj => by
        unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hj]
      have h' : (r.faces.map fun f => f.2.2)[r.wlpBigonIdx d]'(by simpa using hFl.bigonIdx_lt) =
          (r.faces.map fun f => f.2.2)[r.wlpBeyondIdx d]'(by simpa using hiY) := by
        simp only [List.getElem_map]
        rw [← hcont _ hFl.bigonIdx_lt, ← hcont _ hiY, hcB, h]
      exact (List.Nodup.getElem_inj_iff hS.contentsFree.1).mp h'
    have hY := hOld _ hiY hneY e he
    rw [hcY] at hY
    refine hY e'.2.1 ?_
    have hm' : e'.2.1 ∈ codesAt (Record.nodeTagged Cat K R₀ (r.wlpPreNode ops cT dT d)) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he'
    -- the codes of the rotated node are those of the old one
    unfold Record.wlpPreNode at hm'
    set s₀ := r.wlpTrackS₀ ops cT dT d with hs₀
    have hW : WlpExt (wlpRotStep ops s₀ (r.wlpFormBeyond d) ((r.wlpPre d).map r.wlpItemPair)).1
        (wlpContent ops (leafEmission ops cT dT) r d U new).1 :=
      ((wlpJuxtStep_ext ops _ (((leafEmission ops cT dT).forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩)
        _).trans (wlpCloseStep_ext _ _ (itemsLetters s₀.program new) U)).trans (wlpRotStep_ext ops _ _ _)
    have hxg : (wlpRotStep ops s₀ (r.wlpFormBeyond d) ((r.wlpPre d).map r.wlpItemPair)).1.Extends R₀ := by
      obtain ⟨⟨m1, h1⟩, ⟨n1, h1'⟩⟩ := hW
      exact ⟨⟨m1, by show R₁.program = _; rw [hRp₁, h1]⟩, ⟨n1, by show R₁.exprs = _; rw [hRe₁, h1']⟩⟩
    rcases hpre : (r.wlpPre d).map r.wlpItemPair with _ | ⟨x₀, l₀⟩
    · rw [hpre] at hm'; exact hm'
    · rw [hpre] at hm' hxg
      set s₀' : Record := { s₀ with program := (wlpDualNode s₀.program (x₀ :: l₀)).2 } with hs₀'
      have hx₁ := hxg
      have h4 : R₀.exprs[s₀'.exprs.length + 4]? =
          some (.rotate (r.wlpFormBeyond d).node (itemsString s₀.program (x₀ :: l₀)).length) :=
        getElem?_of_pushExprs (s := s₀') hx₁ rfl
      have hnY : (r.wlpFormBeyond d).node < r.exprs.length := (hFsl _ hmY).1
      obtain ⟨src, tgt, hlnY, -⟩ := hS.formItems _ hmY
      have hlegs : R₀.exprLegs K (r.wlpFormBeyond d).node = r.exprLegs K (r.wlpFormBeyond d).node :=
        exprLegs_extend hK hext₀ hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hnY
      have hlnY' : R₀.exprLegs K (r.wlpFormBeyond d).node = some ([], tgt) := by rw [hlegs, hlnY]
      have hs₀l : r.exprs.length ≤ s₀'.exprs.length := by
        show r.exprs.length ≤ (r.exprs ++ _).length; simp
      obtain ⟨cY, cC, -, -, hp4⟩ := plusAt_rotate Cat K hE₀.typed h4 (by omega) (hE₀.plusAt hlnY') hlnY'
      rw [show (wlpRotStep ops s₀ (r.wlpFormBeyond d) (x₀ :: l₀)).2.node = s₀'.exprs.length + 4 from rfl,
        nodeTagged_eq_of_plusAt hp4, codesAt_rotE] at hm'
      exact hm'
  · -- the codes lie below the record of the alignment
    rcases codeJ e he with hW | ⟨e₀, he₀, h₀⟩
    · exact (lW _ hW).2
    · have := markers_code_lt htr hP.covered _ e₀ he₀; rw [h₀] at this; omega

end SymPlGH.Paper.Section14Record
