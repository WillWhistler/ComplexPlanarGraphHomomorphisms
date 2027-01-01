module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsBeyond
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacCovered
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunsOfAt
public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots

/-!
# The runs of the stored forms after the vacuum step (Theorem 14.10, `The content`; Lemma 14.23)

The record after the vacuum step keeps the runs of its stored forms (`vacFull_formsRun`). Its nodes have their
expansions, and its rotation maps carry the runs of the forms (`Record.rotRunsAt_holds`, from the sides of its rotation
maps). The old forms keep their runs (`vacFull_formsRun_of_new`). The form of the emitted vector of the disk has the runs
of its map against its node (`formAtX_vacDiskRight`, `formAtX_vacDiskNone`), with the codes of the gathering of the right
wire and those of the old map. The form of the face beyond starts from the old form of its content, whose runs, target
items and codes pass to the record after the step (`vacFormInvAt_start`), and keeps the invariant of the form through
the rotation by `Y₁`, the juxtaposition with `β_N` and the rotation by `Y₂` (`FormStepI.vacRot`, `FormStepJ.vacJuxt`).
The codes of the new forms are distinct and apart from those of the other contents, which lie below other nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

theorem ENode.mem_refs_of_sideRefs_vac {e : ENode} {m : ℕ} (h : m ∈ e.sideRefs) : m ∈ e.refs := by
  cases e with
  | rotMap tR tL j k =>
    simp only [ENode.sideRefs, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  | _ => simp [ENode.sideRefs] at h

/-- **The target items of the content of a face are nodes of the program**, on every extension of a record with the
invariants of a stage whose expressions have the shape for their targets. -/
theorem vacTgtNodesAt_content (hK : K.DetachedLocal) {letters : List ℕ} {r R : Record} (hi : StageInv K letters r)
    (hs : ExprsTgtShape r.exprs) (hext : r.Extends R) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    Record.TgtNodesAt K R f.2.2 := by
  obtain ⟨its, hl, -⟩ := hi.contentItems f hf
  have hc : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  have hnt : ∀ e, r.exprs[f.2.2]? = some e → e.isTransport = false := by
    intro e he
    cases ht : e.isTransport
    · rfl
    · have h1 := hs.transports _ e he ht
      obtain ⟨e', he', hm⟩ := List.mem_flatMap.mp h1
      exact absurd (List.mem_flatMap.mpr ⟨e', he', ENode.mem_refs_of_sideRefs_vac hm⟩) (hi.contentsFree.2 f hf)
  have hn := exprLegs_tgt_nodeItems hi.exprLinear hs f.2.2 hnt [] its.flatten hl
  obtain ⟨src', tgt', hl', -, -, hin⟩ := hi.typed f.2.2 hc
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨rfl, rfl⟩ := hl'
  intro sa ta h it hit
  rw [exprLegs_extend hK hext hi.backward hi.exprsBelow (itemsOn_of_wellTyped hi.typed) _ hc, hl] at h
  cases h
  obtain ⟨p, b, rfl⟩ := hn it hit
  have := hin _ (List.mem_append_right _ hit)
  exact itemIsNode_mono hext.programLength_le (by simpa [itemIsNode, Item.InProgram] using this)

/-- **A form with the runs of its map on the expansions and distinct codes has its runs**, at a record whose
contents and maps lie below disjoint nodes. -/
theorem vacFormRuns_of_atX (htr : Cat.TransColour) {R : Record} (hcov : R.Covered Cat K) (hsep : R.BelowSep)
    {g : BVForm} (hg : g ∈ R.forms) (H : Record.FormAtX Cat K R g.map g.node)
    (hnd : (codesAt (Record.nodeTagged Cat K R g.map) 0).Nodup) : Record.FormRuns Cat K R g := by
  obtain ⟨-, back, fwd, bBack, bFwd, NewM, NewC, X⟩ := H
  exact ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    (markers_inj_of_codes_nodup hnd) (codesOther_of_belowSep htr hcov hsep hg)⟩

section Parts

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem vacPushExprs_faces (r : Record) : ∀ es : List ENode, (r.pushExprs es).faces = r.faces
  | [] => rfl
  | e :: es => (vacPushExprs_faces (r.pushExpr e) es).trans rfl

theorem vacPushExprs_forms (r : Record) : ∀ es : List ENode, (r.pushExprs es).forms = r.forms
  | [] => rfl
  | e :: es => (vacPushExprs_forms (r.pushExpr e) es).trans rfl

theorem vacRotStep_faces (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    (vacRotStep ops r₀ Y rf).1.faces = rf.1.faces := by
  unfold vacRotStep
  split
  · rfl
  · rw [vacPushExprs_faces]; rfl

theorem vacRotStep_forms' (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    (vacRotStep ops r₀ Y rf).1.forms = rf.1.forms := by
  unfold vacRotStep
  split
  · rfl
  · rw [vacPushExprs_forms]; rfl

theorem vacJuxtStep_faces (N pA : ℕ) (rf : Record × BVForm) : (vacJuxtStep ops N pA rf).1.faces = rf.1.faces := by
  unfold vacJuxtStep
  dsimp only
  rw [vacPushExprs_faces]
  exact vacPushExprs_faces _ _

theorem vacJuxtStep_forms' (N pA : ℕ) (rf : Record × BVForm) : (vacJuxtStep ops N pA rf).1.forms = rf.1.forms := by
  unfold vacJuxtStep
  dsimp only
  rw [vacPushExprs_forms]
  exact vacPushExprs_forms _ _

end Parts

section Run

variable {Kt : OpenKit} {letters : List ℕ}

/-- **The runs of the stored forms after the vacuum step** (see the head of the file). -/
theorem vacFull_formsRun {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps)
    (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    {fm : BVForm} {N : ℕ} (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hFC : Cat.FormsCovered K ops) (hinj : Cat.LettersApart)
    (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
      ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hP : PlusInv Cat K r) (hs : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hW' : PlusRunInvW Cat K (r.vacFull ops i)) : Record.FormsRun Cat K (r.vacFull ops i) := by
  have hS := C.stage
  have hG := hS.growInv
  have hSF := vacFull_stageInv C hF hK hdim PL ops hrot M hbl hvac
  have hcov' := vacFull_covered C hF hK hdim PL ops hrot M hbl hvac hCat hrc hFC hP.covered
  have hsep := vacFull_belowSep C hF hK hdim PL ops hrot M hbl hvac
  set F := r.vacFull ops i with hFdef
  have hpos' : ∀ q < F.program.length, ¬ Record.SharedLeaf K F q →
      0 < ((Cat.plusProgram F.program).word (Cat.flatAddr F.program q)).length :=
    fun q hq _ => Record.flatWord_pos hSp hSF.programOn hSF.wordsNonempty q hq
  have hX : Record.ExpOKP Cat K F := ⟨⟨hWL _, hOW _, hSF.typed, hcov'⟩, hpos'⟩
  have hE : Record.PipeOK Cat K F :=
    ⟨hX, Record.rotRunsAt_holds hX htr (vacFull_rotSides_of_ctx ops hrot C hF hrs) hnil happ⟩
  refine vacFull_formsRun_of_new C hF hK hdim PL ops hrot M hbl hvac htr hCat hNew hP hcov' hW' hpos' ?_
  intro g hg hnew f hf hcf
  -- the parts of the step
  obtain ⟨-, -, ⟨fm', hfm', hmem, hnode⟩, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  rw [hfm] at hfm'
  cases hfm'
  obtain ⟨hfs, hR, hLb, -⟩ := vac_formParts hS hF hmem
  obtain ⟨hfs₂, hR₂, hL₂, -⟩ := vac_formParts hS hF hmem₂
  have hNb : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hYn, -, -, -, -⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  obtain ⟨hnl, hml, -⟩ := hFsl fm hmem
  obtain ⟨hnl₂, hml₂, -⟩ := hFsl fm₂ hmem₂
  set n := r.exprs.length with hn
  set fi := r.vacFaceIdx i with hfi
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfj
  set r₁ := r.vacTrees i (K.wire N) with hr₁
  set r₂ := vacDiskStep ops ops.unitTag r.program.length fi fm r₁ with hr₂
  set Y₁ := (r.vacSplit i (K.wire N)).1
  set Y₂ := (r.vacSplit i (K.wire N)).2
  set rf₁ := vacRotStep ops r Y₁ (r₂, fm₂) with hrf₁
  set rf₂ := vacJuxtStep ops N r.program.length rf₁ with hrf₂
  set rf₃ := vacRotStep ops r Y₂ rf₂ with hrf₃
  set dF : BVForm := ⟨vacDiskNode n fm.right, fm.right, none, vacDiskMap n fm.right⟩ with hdF
  have hFe : F = (rf₃.1.vacSetContent fj rf₃.2.node).vacSetForm fm₂.node rf₃.2 := by
    rw [hFdef, vacFull_eq ops hfm hL hfm₂]; rfl
  have e₃ : rf₃.1.Extends F := by rw [hFe]; exact (vacExt_setContent _ _ _).vacTrans (vacExt_setForm _ _ _)
  have e₂ : rf₂.1.Extends F := (vacExt_rotStep ops r Y₂ rf₂).vacTrans e₃
  have e₁ : rf₁.1.Extends F := (vacExt_juxtStep ops N r.program.length rf₁).vacTrans e₂
  have e₀ : r₂.Extends F := (vacExt_rotStep ops r Y₁ (r₂, fm₂)).vacTrans e₁
  have hp₂ := (vacDiskStep_parts ops ops.unitTag r.program.length fi fm r₁).1
  have he₂ := (vacDiskStep_parts ops ops.unitTag r.program.length fi fm r₁).2.1
  have e₁₂ : r₁.Extends r₂ := ⟨⟨_, hp₂⟩, ⟨_, he₂⟩⟩
  have eR : r.Extends F := ((vacTrees_extends r i (K.wire N)).vacTrans e₁₂).vacTrans e₀
  have hl₁ : r₁.exprs.length = n := by rw [hr₁, vacTrees_exprs]
  -- the forms of the record after the step
  have hforms : F.forms = (r.forms.map fun h => if h.node = fm.node then dF else h).map
      fun h => if h.node = fm₂.node then rf₃.2 else h := by
    have f₃ : rf₃.1.forms = r₂.forms := by
      rw [hrf₃, vacRotStep_forms', hrf₂, vacJuxtStep_forms', hrf₁, vacRotStep_forms']
    have f₂ : r₂.forms = r.forms.map (fun h => if h.node = fm.node then dF else h) := by
      rw [hr₂]; unfold vacDiskStep; dsimp only
      simp only [Record.vacSetForm, Record.vacSetContent]
      rw [vacPushExprs_forms]; rfl
    rw [hFe]
    simp only [Record.vacSetForm, Record.vacSetContent]
    rw [f₃, f₂]
  -- the contents of the disk and of the face beyond
  have hfiL := C.site.fi_lt
  have hfjL := C.site.fj_lt
  have hne := C.site.ne
  have hlenF : F.faces.length = r.faces.length := by
    rw [hFe]
    simp only [Record.vacSetForm, Record.vacSetContent, List.length_modify, hrf₃, vacRotStep_faces, hrf₂,
      vacJuxtStep_faces, hrf₁, hr₂, (vacDiskStep_parts ops ops.unitTag r.program.length fi fm r₁).2.2]
    exact (vac_readings C (K.wire N)).1
  have hcD : Record.faceContent F fi = dF.node := by
    show (F.faces.getD fi ([], [], 0)).2.2 = _
    rw [hFdef]; exact vacFull_disk_content ops hfm hL hfiL hne
  have hcB : Record.faceContent F fj = rf₃.2.node := by
    show (F.faces.getD fj ([], [], 0)).2.2 = _
    have hl₃ : fj < (rf₃.1.vacSetContent fj rf₃.2.node).faces.length := by
      rw [show (rf₃.1.vacSetContent fj rf₃.2.node).faces.length = F.faces.length by rw [hFe]; rfl, hlenF]; exact hfjL
    rw [hFe]
    show ((rf₃.1.faces.modify fj fun f => (f.1, f.2.1, rf₃.2.node)).getD fj ([], [], 0)).2.2 = _
    rw [getD_modify_lt _ _ _ _ _ (by simpa [Record.vacSetContent] using hl₃)]
    simp
  have noSh : ∀ {f' : ℕ}, f' < F.faces.length →
      Record.NoShOcc Cat K F (Record.nodeTagged Cat K F (Record.faceContent F f')) :=
    fun hf' q hq p x hx => hW'.sharedNoOcc q (vacSharedLeaf_lt hq) hq p (.content _ x) ⟨hf', hx⟩
  -- the codes of the old map of the disk
  obtain ⟨_, _, _, _, _, _, H⟩ := hP.forms fm hmem fi hfiL (by rw [hnode]; rfl)
  have hcJ : codesAt (Record.nodeTagged Cat K F fm.map) 0 = codesAt (Record.nodeTagged Cat K r fm.map) 0 :=
    codesAt_lift hCat hK hG hP.covered eR hml
  have hndJ : (codesAt (Record.nodeTagged Cat K F fm.map) 0).Nodup := by
    rw [hcJ]; exact (codesAt_nodup_iff _).mpr H.codes
  have hltJ : ∀ x ∈ codesAt (Record.nodeTagged Cat K F fm.map) 0, (legOfCode x).1 < n := by
    intro x hx
    rw [hcJ, ← markers_codes] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact markers_code_lt htr hP.covered _ e he
  have hg' := hg
  rw [hforms] at hg'
  obtain ⟨g₀, hg₀, hcase⟩ := mem_forms_two hg'
  rcases hcase with ⟨-, -, rfl⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · -- the emitted vector of the disk
    have hdisk : ∀ k (en : ENode), (vacDiskNodes ops ops.unitTag n fm.map r.program.length r₁.program.length
        (r₁.program.length + 1) fm.right)[k]? = some en → F.exprs[n + k]? = some en := by
      intro k en hk
      have : r₂.exprs[n + k]? = some en := by
        rw [he₂, List.getElem?_append_right (by rw [hl₁]; omega), hl₁, Nat.add_sub_cancel_left]; exact hk
      exact e₀.getElem?_mg this
    have hshD := noSh (show fi < F.faces.length by rw [hlenF]; exact hfiL)
    rw [hcD] at hshD
    rcases hr' : fm.right with _ | b
    · have hdF : dF = ⟨n + 5, none, none, n + 3⟩ := by rw [hdF, hr']; rfl
      rw [hdF] at hshD ⊢
      have hd : ∀ k (en : ENode), (vacDiskNodes ops ops.unitTag n fm.map r.program.length r₁.program.length
          (r₁.program.length + 1) none)[k]? = some en → F.exprs[n + k]? = some en :=
        fun k en h => hdisk k en (by rw [hr']; exact h)
      obtain ⟨FX, hc⟩ := formAtX_vacDiskNone hX (hd 0 _ rfl) (hd 1 _ rfl) (hd 2 _ rfl) (hd 3 _ rfl) (hd 4 _ rfl)
        (hd 5 _ rfl) hml hshD
      exact vacFormRuns_of_atX htr hcov' hsep (by rw [← hdF]; exact hg) FX (by rw [hc]; exact hndJ)
    · have hdF : dF = ⟨n + 7, some b, none, n + 5⟩ := by rw [hdF, hr']; rfl
      rw [hdF] at hshD ⊢
      have hd : ∀ k (en : ENode), (vacDiskNodes ops ops.unitTag n fm.map r.program.length r₁.program.length
          (r₁.program.length + 1) (some b))[k]? = some en → F.exprs[n + k]? = some en :=
        fun k en h => hdisk k en (by rw [hr']; exact h)
      obtain ⟨FX, k, hc⟩ := formAtX_vacDiskRight hX (hd 0 _ rfl) (hd 1 _ rfl) (hd 2 _ rfl) (hd 3 _ rfl)
        (hd 4 _ rfl) (hd 5 _ rfl) (hd 6 _ rfl) (hd 7 _ rfl) hml hshD
      refine vacFormRuns_of_atX htr hcov' hsep (by rw [← hdF]; exact hg) FX ?_
      rw [hc]
      have hW := legCodesIn_wrapOcc (Cat := Cat) F.program n 0 k (Cat.flatW (legWord F.program [r₁.program.length + 1]))
        (Cat.flatW (legWord F.program [r₁.program.length + 1]))
      refine List.nodup_append.mpr ⟨hW.1, hndJ, fun x hx y hy hxy => ?_⟩
      obtain ⟨jj, o, -, -, rfl⟩ := hW.2 x hx
      have := hltJ y hy
      rw [← hxy, legOfCode_legCode] at this
      simp only at this; omega
  · exact absurd h (by have : fm₂.node < n := hnl₂; rw [hdF]; cases fm.right <;> simp [vacDiskNode] <;> omega)
  · -- the face beyond
    have hb₀ : FormBelow (r₂, fm₂) := by
      have hl₂ : n ≤ r₂.exprs.length := by rw [he₂, List.length_append, hl₁]; omega
      have a1 : fm₂.map < r₂.exprs.length := by omega
      have a2 : fm₂.node < r₂.exprs.length := by omega
      exact ⟨a1, a2⟩
    obtain ⟨S₁, hb₁⟩ := FormStepI.vacRot (Cat := Cat) (K := K) ops r Y₁ hb₀
    -- the wires of the rotated form are bank wires, and the letter of `N` stands at `pA`
    have hPx := progExt_of_extends Cat hCat hS.backward eR
    have hpA₁ : r.program.length < r₁.program.length := by
      rw [hr₁, vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
    have hl₁₂ : r₁.program.length ≤ r₂.program.length := by rw [hp₂, List.length_append]; omega
    have hle₁ : r₂.program.length ≤ rf₁.1.program.length := vacExtends_length (vacExt_rotStep ops r Y₁ (r₂, fm₂))
    have C₁ : VacCovIn Cat K F (r₁, fm₂) :=
      ⟨e₁₂.vacTrans e₀, fun e he => PlusCatalogue.nodeCovered_ext Cat hPx K hK e (hS.exprsBelow e he) (hP.covered e he),
        hR₂, hL₂⟩
    have C₂ := C₁.disk ops hFC hpA₁ hR e₀
    have C₃ := C₂.rot ops hrc hSF.programOn r Y₁
      (fun it h => lt_of_lt_of_le (hYn it (List.mem_append_left _ h))
        (show r.program.length ≤ r₂.program.length by omega)) e₁
    have hpw : rf₁.1.program.word r.program.length = [K.wire N] := by
      obtain ⟨m, hm⟩ := ((vacExt_rotStep ops r Y₁ (r₂, fm₂))).program
      obtain ⟨m', hm'⟩ := e₁₂.program
      show rf₁.1.program.word r.program.length = _
      rw [hm, show (r₂, fm₂).1.program = r₂.program from rfl, hm', List.append_assoc, word_prefix _ _ _ hpA₁,
        vacTrees_word_pA]
    have hbank : ∀ b ∈ slOptWires rf₁.2.right rf₁.2.left ++ [N], ∃ s, K.bank s (K.wire b) := by
      intro b hb
      simp only [slOptWires, List.mem_append, Option.mem_toList, List.mem_singleton] at hb
      rcases hb with (hb | hb) | rfl
      · exact ⟨true, C₃.right b hb⟩
      · exact ⟨false, C₃.left b hb⟩
      · exact ⟨false, hNb⟩
    obtain ⟨J₂, hb₂⟩ := FormStepJ.vacJuxt hinj htr hcolW ops N r.program.length hb₁ hbank (show r.program.length < rf₁.1.program.length by omega) hpw
    obtain ⟨S₃, -⟩ := FormStepI.vacRot (Cat := Cat) (K := K) ops r Y₂ hb₂
    have J : FormStepJ Cat K (r₂, fm₂) rf₃ := S₁.toJ.trans (J₂.trans S₃.toJ)
    have hshB := noSh (show fj < F.faces.length by rw [hlenF]; exact hfjL)
    rw [hcB] at hshB
    obtain ⟨hsh₂, hJ⟩ := J.runs F e₃ hE hshB
    -- the old form of the face beyond on the expansions of the record after the step
    have hcj : Record.faceContent r fj = fm₂.node := by rw [hnode₂]; rfl
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H₂⟩ := hP.forms fm₂ hmem₂ fj hfjL hcj
    have hno := vacNoOcc_shared_ext hCat hNew hK hG hP.covered eR hP.runs hfjL (by rw [hcj]; exact hnl₂)
    rw [hcj] at hno
    have hE' : ∀ e ∈ r.exprs, e.NodesBelow F.program.length := fun e he =>
      ENode.nodesBelow_mono eR.programLength_le e (hG.exprsBelow e he)
    have X := formRunsX_lift_shared htr hCat hNew hK hG hP.covered eR hSF.backward hE' hml₂ hnl₂
      (fun q h1 _ => hno q h1) (fun q h1 _ => hsh₂ q h1) hpos' (formRunsX_of_formRunsE H₂)
    obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems fm₂ hmem₂
    have hlegs : ∀ j < r.exprs.length, F.exprLegs K j = r.exprLegs K j := fun j hj =>
      exprLegs_extend hK eR hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) j hj
    have hcodes := codesAt_lift hCat hK hG hP.covered eR hml₂
    have hfmem : r.faces.getD fj ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hfjL]; exact List.getElem_mem hfjL
    have I₀ : Record.FormInvAt Cat K F fm₂ 0 r₂.exprs.length := by
      refine ⟨⟨⟨src, tgt, by rw [hlegs _ hml₂, hlm], by rw [hlegs _ hnl₂, hln]⟩, _, _, _, _, _, _, X⟩, ?_, ?_, ?_⟩
      · rw [hnode₂]; exact vacTgtNodesAt_content hK hS hs eR hfmem
      · rw [hcodes]; exact (codesAt_nodup_iff _).mpr H₂.codes
      · intro x hx
        rw [hcodes, ← markers_codes] at hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := markers_code_lt htr hP.covered _ e he
        have hl₂ : n ≤ r₂.exprs.length := by rw [he₂, List.length_append, hl₁]; omega
        exact ⟨Nat.zero_le _, by omega⟩
    obtain ⟨FX, -, hnd, -⟩ := hJ 0 (Nat.zero_le _) I₀
    exact vacFormRuns_of_atX htr hcov' hsep hg FX hnd
  · obtain ⟨h0, -⟩ := hFsl _ hg₀
    exact absurd hnew (by omega)

end Run

end SymPlGH.Paper.Section14Record
