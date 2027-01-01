module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormRetireInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoveredOp
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipelineFinal
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunsOfAt
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordRotSidesMoveShadedLeaf

/-!
# The shaded doubled leaf keeps the runs of the stored forms (Lemma 14.22, proof of Lemma 14.23)

The pipeline of the shaded doubled leaf (`shadedLeafOpAt`) starts from the stored form of the content of the face `W`
and rotates it, retires the closed tree of the leaf, and then either rotates it by the white corner of the hub and
closes the removed crossings of the hub, or retires the closed tree of the hub; each step keeps the invariant of the
form (`FormStepI`, `FormStepJ`). On the record after the move, whose nodes have their expansions and whose rotation
maps carry the runs of the forms (`Record.PipeOK`), the form of the new content therefore has the runs of its map
against its node, with distinct codes naming nodes of the expressions; so it has its runs
(`Record.formRuns_of_formAtX`). The old stored forms of the other contents keep their runs from the record with the
program of the normal forms (`formRunsX_lift_shared`): a leaf shared only before occurs in no old content by the runs
of the diagram before, a leaf shared only after by the runs of the diagram after (`sl_formsRun_finish`). Hence the
record after the move keeps the runs of its stored forms (`shadedLeafOpAt_formsRun`, `slFormsPlus_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ}

/-! ## The stored forms after the pipeline -/

section Finish

variable (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
include htr hCat hNew hK

/-- **The stored forms after the pipeline have their runs**: the record `r'` holds the old forms of the other
contents and the form `rfF.2` reached from the form of the content of `W` by a pipeline; every content of `r'` is
the node of that form or the content of a face of `r`. -/
theorem sl_formsRun_finish {r : Record} {d : ℕ} (hI : RunInv K r) (hF : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hs : ExprsTgtShape r.exprs)
    (hP : PlusInv Cat K (r.slGrow d)) (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {rfF : Record × BVForm} (J : FormStepJ Cat K (r.slRf₀ d) rfF) {r' : Record} (hX : rfF.1.Extends r')
    (hI' : RunInv K r') (hE' : Record.PipeOK Cat K r') (hW' : PlusRunInvW Cat K r')
    (hforms : r'.forms = r.slForms₀ d ++ [rfF.2])
    (hfaces : ∀ f < r'.faces.length, Record.faceContent r' f = rfF.2.node ∨
      ∃ f₀ < r.faces.length, Record.faceContent r f₀ = Record.faceContent r' f) :
    Record.FormsRun Cat K r' := by
  have hG := Record.slGrow_growInv hK hI hon d
  have hR : (r.slGrow d).Extends r' := slExt_trans J.ext hX
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  have hnd : ((r.slForms₀ d ++ [rfF.2]).map BVForm.node).Nodup := by rw [← hforms]; exact hI'.formsNodup.1
  have hE₀ : ∀ e ∈ (r.slGrow d).exprs, e.NodesBelow r'.program.length := fun e he =>
    ENode.nodesBelow_mono hR.programLength_le e (hG.exprsBelow e he)
  intro fm hfm f hf hc
  have hfm' := hfm
  rw [hforms] at hfm'
  rcases List.mem_append.mp hfm' with hold | hnew
  · -- an old form
    have hm : fm ∈ r.forms := (List.mem_filter.mp hold).1
    obtain ⟨hnl, hml, -⟩ := hFsl fm hm
    rcases hfaces f hf with hcn | ⟨f₀, hf₀, hc₀⟩
    · exfalso
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map_of_mem hold) _ (List.mem_singleton_self _) (by rw [← hc, hcn])
    · have hcg : Record.faceContent (r.slGrow d) f₀ = fm.node := by rw [← hc, ← hc₀]; rfl
      obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.forms fm hm f₀ hf₀ hcg
      have hno := noOcc_shared_ext hCat hNew hK hG hP.covered hR hP.runs hf₀ (by rw [hcg]; exact hnl)
      rw [hcg] at hno
      have X := formRunsX_lift_shared htr hCat hNew hK hG hP.covered hR hI'.backward hE₀ hml hnl
        (fun q h1 _ => hno q h1)
        (fun q h1 _ p x hx => hW'.sharedNoOcc q (Record.sharedLeaf_lt h1) h1 p (.content f x) ⟨hf, by rw [hc]; exact hx⟩)
        hE'.pos (formRunsX_of_formRunsE H)
      exact ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
        (codes_lift hCat hK hG hP.covered hR hml H.codes) (codesOther_of_belowSep htr hE'.cov hI'.belowSep hfm)⟩
  · -- the form of the new content
    rw [List.mem_singleton] at hnew
    subst hnew
    have hsh : Record.NoShOcc Cat K r' (Record.nodeTagged Cat K r' rfF.2.node) := fun q hq p x hx =>
      hW'.sharedNoOcc q (Record.sharedLeaf_lt hq) hq p (.content f x) ⟨hf, by rw [hc]; exact hx⟩
    obtain ⟨hsh₀, Fm⟩ := J.runs r' hX hE' hsh
    obtain ⟨-, -, hgn⟩ := Record.slFormOf_W hF hiW
    have hsh₀' : Record.NoShOcc Cat K r' (Record.nodeTagged Cat K r' (r.slW d).2.2) := by
      have e : (r.slRf₀ d).2.node = (r.slW d).2.2 := hgn
      rw [← e]; exact hsh₀
    have S := sl_start_formInvAt htr hCat hNew hK hI hF hon hs hP hiW hR hI'.backward hE'.pos hsh₀'
    have FI := Fm 0 (Nat.zero_le _) S
    exact Record.formRuns_of_formAtX htr hE'.cov hI' hfm FI.1 FI.2.2.1

end Finish

/-! ## The operation -/

section Op

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
  (hinj : Cat.LettersApart)
  (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
    ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
  (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
include htr hCat hNew hK hinj hcolW hrc hFC hbl

/-- **The shaded doubled leaf read at `d` keeps the runs of the stored forms** (Lemma 14.22, proof of Lemma 14.23),
from the record with the program of the normal forms, when the boxes of the closed trees are covered, at a record
after the move whose nodes have their expansions, whose rotation maps carry the runs of the forms and which keeps the
runs of its diagram. -/
theorem shadedLeafOpAt_formsRun {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ} {r : Record}
    (hI : RunInv K r) (hF : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hs : ExprsTgtShape r.exprs)
    (d : ℕ) (hP : PlusInv Cat K (r.slGrow d)) (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (htu : SLBoxReady Cat K test (r.graph.slSide d) (r.slLeafTree d) (r.slProgram d))
    (hth : r.graph.slFinal d = true → SLBoxReady Cat K test (!r.graph.slSide d) (r.slHubTree d) (r.slProgram d))
    (hcf : ∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length)
    {r' : Record} (hop : shadedLeafOpAt ops test scale r d = some r') (hI' : RunInv K r')
    (hE' : Record.PipeOK Cat K r') (hW' : PlusRunInvW Cat K r') : Record.FormsRun Cat K r' := by
  have hlen := Record.sl_program_le hI d
  have hit := Record.sl_items_lt hI d
  have hY : ∀ it ∈ r.slY₀ d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have hA : ∀ it ∈ r.slA d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have hR : ∀ it ∈ r.slSegR d, it.node < r.program.length := fun it h => hit it (by simp [h])
  obtain ⟨-, hgm, -⟩ := Record.slFormOf_W hF hiW
  obtain ⟨hnl, hml, -⟩ := ((formsSound_iff K Kt r).mp hF).1 _ hgm
  have B₀ : FormBelow (r.slRf₀ d) := ⟨hml, hnl⟩
  have h0 := sl_covOK_start (Cat := Cat) (letters := letters) hI hon d hP.covered
    ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2)
  have p0 : ProgOK (r.slProgram d) ({ r with program := r.slProgram d } : Record) := ⟨[], by simp⟩
  have h1 := slCovOK_slRotItems ops hCat hK hrc ((r.slY₀ d).map r.slItemFlag) h0 (sl_flags_lt hY hlen)
  have p1 := progOK_slRotItems ops ((r.slY₀ d).map r.slItemFlag)
    (rf := (_, r.slFormOf ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2))) p0
  have h2 := slCovOK_slRotItems ops hCat hK hrc ((r.slA d).map r.slItemFlag) h1
    (sl_flags_lt hA (hlen.trans p1.length_le))
  have p2 := progOK_slRotItems ops ((r.slA d).map r.slItemFlag) p1
  have h2' : SLCovOK Cat K letters (r.slRf₂ ops d) := h2
  have p2' : ProgOK (r.slProgram d) (r.slRf₂ ops d).1 := p2
  obtain ⟨S₁, B₁⟩ := FormStepI.slRotItems (Cat := Cat) (K := K) ops ((r.slY₀ d).map r.slItemFlag) B₀
  obtain ⟨S₂, B₂⟩ := FormStepI.slRotItems (Cat := Cat) (K := K) ops ((r.slA d).map r.slItemFlag) B₁
  have J₂ : FormStepJ Cat K (r.slRf₀ d) (r.slRf₂ ops d) := (S₁.trans S₂).toJ
  have B₂' : FormBelow (r.slRf₂ ops d) := B₂
  have hst : ∀ c ∈ r.slStubs d, c.2.1 < (r.slRf₂ ops d).1.program.length :=
    fun c hc => lt_of_lt_of_le (Record.sl_stubs_lt hI d c hc) p2'.length_le
  have hcu : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slRf₂ ops d).1.program.length :=
    fun x hx => lt_of_lt_of_le (Record.sl_tu₀_clear_contour_lt hI d x hx) p2'.length_le
  have hVb : ∀ x ∈ r.slV d, x.1 < (r.slRf₂ ops d).1.program.length := fun x hx =>
    lt_of_lt_of_le (Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx)) p2'.length_le
  have hcf' : ∀ C, some (r.slCfine d) = some C → ∀ x ∈ C, x.1 < (r.slRf₂ ops d).1.program.length := by
    intro C hC x hx
    cases hC
    exact lt_of_lt_of_le (hcf x hx) p2'.length_le
  have h3 : ∀ N, test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      (FormStepJ Cat K (r.slRf₂ ops d) (r.slRf₃ ops scale d N) ∧ FormBelow (r.slRf₃ ops scale d N)) ∧
      SLCovOK Cat K letters (r.slRf₃ ops scale d N) ∧ ProgOK (r.slProgram d) (r.slRf₃ ops scale d N).1 :=
    fun N hN => ⟨FormStepJ.slRetire ops hCat hK hinj htr hcolW hFC hbl scale (r.graph.slSide d) (r.slLeafTree d)
      (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d)) h2' B₂' (htu N hN _ p2') hst hcu hVb hcf',
      slCovOK_slRetire ops hCat hK hrc hFC hbl scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
        (r.slV d) (r.slNX d) (some (r.slCfine d)) h2' (htu N hN _ p2') hst hcu hVb hcf',
      progOK_slRetire ops scale _ _ _ N _ _ _ _ p2'⟩
  cases hf : r.graph.slFinal d
  · obtain ⟨N, hN, hp, he, hforms, hfaces⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
    obtain ⟨⟨J₃, B₃⟩, -, -⟩ := h3 N hN
    obtain ⟨S₄, B₄⟩ := FormStepI.slRotItems (Cat := Cat) (K := K) ops ((r.slSegR d).map r.slItemFlag) B₃
    obtain ⟨S₅, -⟩ := FormStepI.slStubCloses (Cat := Cat) (K := K) (r.slStubsH d) (r.slReading₀ d) B₄
    have J : FormStepJ Cat K (r.slRf₀ d) ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1) :=
      J₂.trans (J₃.trans (S₄.trans S₅).toJ)
    refine sl_formsRun_finish htr hCat hNew hK hI hF hon hs hP hiW J
      ⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨[], by rw [he, List.append_nil]⟩⟩ hI' hE' hW' hforms ?_
    intro f hf'
    have hfl : f < r.faces.length := by rw [hfaces, List.length_mapIdx] at hf'; exact hf'
    by_cases hW : f = Section14Record.faceOf r (r.graph.L d)
    · left
      unfold Record.faceContent
      rw [List.getD_eq_getElem _ _ hf']
      simp only [hfaces, List.getElem_mapIdx, hW, ↓reduceIte]
      rfl
    · right
      refine ⟨f, hfl, ?_⟩
      unfold Record.faceContent
      rw [List.getD_eq_getElem _ _ hf', List.getD_eq_getElem _ _ hfl]
      simp only [hfaces, List.getElem_mapIdx, hW, ↓reduceIte]
      rfl
  · obtain ⟨N, N', hN, hN', hp, he, hforms, hfaces⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hf
    obtain ⟨⟨J₃, B₃⟩, h3c, p3⟩ := h3 N hN
    obtain ⟨J₄, -⟩ := FormStepJ.slRetire ops hCat hK hinj htr hcolW hFC hbl scale (!r.graph.slSide d)
      (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none h3c B₃ (hth hf N' hN' _ p3)
      (fun c hc => lt_of_lt_of_le (Record.sl_stubs_lt hI d c hc) p3.length_le)
      (fun x hx => lt_of_lt_of_le (Record.sl_th₀_clear_contour_lt hI d hf x hx) p3.length_le)
      (fun x hx => lt_of_lt_of_le (Record.sl_th₀_contour_lt hI d hf x hx) p3.length_le) (fun C hC => by cases hC)
    have J : FormStepJ Cat K (r.slRf₀ d) (r.slRf₄F ops scale d N N') := J₂.trans (J₃.trans J₄)
    refine sl_formsRun_finish htr hCat hNew hK hI hF hon hs hP hiW J
      ⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨[], by rw [he, List.append_nil]⟩⟩ hI' hE' hW' hforms ?_
    intro f hf'
    left
    rw [hfaces] at hf'
    simp only [List.length_singleton, Nat.lt_one_iff] at hf'
    subst hf'
    unfold Record.faceContent
    rw [hfaces]
    rfl

end Op

/-! ## At a record of the run -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The shaded doubled leaf keeps the runs of the stored forms** (Lemma 14.22, proof of Lemma 14.23): for a kit
whose open laws hold, with the box test of Lemma 14.22 and boxes that are base-vector forms of the kit, a catalogue
that covers the transports of the rotations, the base vectors, gathering maps and the number `1`, and the boxes of the
closed trees, whose words are listed, old and spelled and whose wires of the banks carry no colours, and whose
transports compose, when the shaded doubled leaf is a move of the run whose rotations take the inverse maps. -/
theorem slFormsPlus_of (laws : KitLaws Kt letters decs) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hinj : Cat.LettersApart)
    (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
      ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
    (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hBC : Cat.BoxCovered K Kt decs)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hcf : ∀ (r : Record) (d : ℕ), RunInv K r → ∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hMS : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hinv : ops.rotInv = true) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    SLFormsPlus D Cat K Kt letters decs PM ops test scale := by
  intro x r d hH hA hP hRS hs hrs r' hop hcov' hW'
  have hM := hMS x r d hH hA
  rw [hop] at hM
  obtain ⟨hH', -⟩ := hM
  obtain ⟨hI', -, -, -, -, -, -, -, -, nm₁, Dt₁, _, _, st₁, -, -, -, hon', -, -⟩ := hH'
  have hX' : Record.ExpOKP Cat K r' :=
    ⟨⟨hWL _, hOW _, hI'.typed, hcov'⟩, fun q hq _ => Record.flatWord_pos hSp hon' hI'.wordsNonempty q hq⟩
  have hE' : Record.PipeOK Cat K r' :=
    ⟨hX', Record.rotRunsAt_holds hX' htr (shadedLeaf_moveSpecRotSides D _ PM ops hinv test scale x r d hH hA hrs r' hop)
      hnil happ⟩
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, hF, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', -, -, hside'⟩ := sl_applies_slDart hde hu hA
  set d' := r.graph.slDart d with hd'
  have hB : Backward (r.slProgram d') := (Record.sl_norm_y hI d' shadedKit₀ false).backward
  have hw : ∀ p < (r.slProgram d').length, (r.slProgram d').word p ≠ [] :=
    Record.sl_progOn hI d' wordClosed_ne hI.wordsNonempty
  have htu : SLBoxReady Cat K test (r.graph.slSide d') (r.slLeafTree d') (r.slProgram d') := by
    have hcase : r.graph.slFinal d' = false ∨ r.graph.slSide d' = true := by
      cases hf : r.graph.slFinal d'
      · exact .inl rfl
      · exact .inr (hside' hf)
    obtain ⟨nm', hok⟩ := sl_leaf_ok_of_holds laws hH ha' hcase
    intro N hN ws' hws
    exact sl_detached_ok hCat hK hBC hBF r.graph _ _ hok hB hw
      (Record.slLeafTree_readoutsSplit hI hRS d' ⟨[], by simp⟩) hN hws
  have hth : r.graph.slFinal d' = true →
      SLBoxReady Cat K test (!r.graph.slSide d') (r.slHubTree d') (r.slProgram d') := by
    intro hfin
    have hs' := hside' hfin
    obtain ⟨nm', hok⟩ := sl_hub_ok_of_holds laws hH ha' hs' hfin
    intro N hN ws' hws
    rw [hs'] at hN ⊢
    exact sl_detached_ok hCat hK hBC hBF r.graph _ _ hok hB hw
      (Record.slHubTree_readoutsSplit hI hRS d' ⟨[], by simp⟩) hN hws
  exact shadedLeafOpAt_formsRun ops htr hCat hNew hK hinj hcolW hrc hFC hbl hI hF hon hs d' hP
    (sl_W_lt hde hu ha') htu hth (hcf r d' hI) hop hI' hE' hW'

end Run

end SymPlGH.Paper.Section14Record
