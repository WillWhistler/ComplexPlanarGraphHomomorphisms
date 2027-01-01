module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteStep
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeGather
public import SymPlGH.Paper.Section14RecordRotSidesStageWLP
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The move for one term at an unshaded doubled leaf keeps the runs of the stored forms (Lemma 14.11, proof of
Lemma 14.23, `A rotation, and the stored forms`)

After the move for one term (`wlpStep`, with the empty leaf tree dropped by `wlpDead`) the stored forms are the old
forms of the contents other than those of the bigon and of the face beyond, and the form of the new content of the
face beyond (`wlpStep_formsShape`).

* An old form keeps its runs (`formRunsX_lift_shared`): a leaf shared only before occurs in no old content by the
  runs of the diagram before the move, a leaf shared only after by the runs of the diagram after it.
* The form of the new content is reached from the stored forms of the bigon and of the face beyond by rotations, the
  emission, the juxtaposition and the closing along `U`. On the record with the program and the expressions after the
  move and one face reading every node (`Record.readAll`) no leaf is shared, and the runs pass along all these steps
  (`Record.leafRun_formAtX`, `wlpRotStep_stage`, `wlpJuxtStep_stage`, `wlpCloseStep_stage`), through the rotation
  maps by their sides (`Record.rotRunsAt_holds`) and through the gathering maps (`Record.gatherRunsAt_of`). They pass
  back to the record after the move, whose shared leaves occur in no content (`formRunsX_congr_shared`). The codes of
  the new map are those of gathering maps of new nodes, then those of the maps of the two old forms, which lie below
  disjoint lists of nodes.

So the move keeps the runs of the stored forms (`wlpStepForms_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The record after the move -/

section Shape

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The program, the expressions, the forms and the contents after the move for one term.** -/
theorem wlpStep_formsShape {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r R : Record} {d : ℕ}
    (h : wlpStep ops lk r d = some R) :
    ∃ U new, R.program = (wlpContent ops lk r d U new).1.program ∧ R.exprs = (wlpContent ops lk r d U new).1.exprs ∧
      R.forms = (r.forms.filter fun h => !(decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2) ||
        decide (h.node = (r.faceWith d).2.2))) ++ [(wlpContent ops lk r d U new).2] ∧
      ∀ g ∈ R.faces, ∃ g₀ ∈ r.faces, g.2.2 = g₀.2.2 ∨ g.2.2 = (wlpContent ops lk r d U new).2.node := by
  unfold wlpStep at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨_, _, rfl, rfl, rfl, ?_⟩
    intro g hg
    obtain ⟨g₀, hg₀, he⟩ := List.mem_filterMap.mp hg
    refine ⟨g₀, hg₀, ?_⟩
    split_ifs at he
    all_goals first
      | (simp only [Option.some.injEq] at he; subst he; first | exact .inl rfl | exact .inr rfl)
      | simp at he

end Shape

/-! ## The runs of the stored forms -/

section Forms

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- A face of a record has an index with its content. -/
theorem face_of_mem_faces {r : Record} {g₀ : List ℕ × List (List RItem) × ℕ} (h : g₀ ∈ r.faces) :
    ∃ f₀ < r.faces.length, Record.faceContent r f₀ = g₀.2.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨i, hi, ?_⟩
  unfold Record.faceContent
  rw [List.getD_eq_getElem _ _ hi]

/-- **The move for one term keeps the runs of the stored forms** (see the head of the file), for a catalogue whose
transports carry no colour, whose letters are apart, listed, old and spelled and whose wires carry no colour letter,
when the inverse transports of the rotations compose. -/
theorem wlpStepForms_of (ops : KitFormOps K Kt' letters bk Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hcolW : ∀ x : Letter, ∀ a ∈ Cat.wl x, Cat.isColour a = false)
    (hinv : ops.rotInv = true) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    WLPStepForms Cat K Kt letters ops (leafEmission ops cT dT) := by
  intro r₁ d r' H hP _ hW' hcov'
  have hS := H.stage
  have hF := H.sound
  have hS' := H.stage'
  have hFsl := ((formsSound_iff K Kt r₁).mp hF).1
  obtain ⟨R, hstep, hR'⟩ := Option.map_eq_some_iff.mp H.step
  have hrsR : R.RotSides := wlpStep_rotSides ops hinv cT dT hS H.shape.faces H.rotSides hstep
  obtain ⟨U, new, hRp, hRe, hRf, hRfc⟩ := wlpStep_formsShape hstep
  subst hR'
  -- the two old forms
  set fB := r₁.bigonForm d with hfB
  set fρ := r₁.wlpFormBeyond d with hfρ
  have hFl := H.shape.faces
  have hiB := hFl.bigonIdx_lt
  have hiY := hFl.beyondIdx_lt
  obtain ⟨fmB, hfoB, hnB⟩ := Record.formOfNode_of_hasForm (s := r₁) (c := (r₁.faceWith d).2.2)
    (((formsSound_iff K Kt r₁).mp hF).2 _ hFl.bigon.1)
  obtain ⟨fmY, hfoY, hnY⟩ := Record.formOfNode_of_hasForm (s := r₁) (c := (r₁.faceWith (r₁.graph.leafKi d)).2.2)
    (((formsSound_iff K Kt r₁).mp hF).2 _ hFl.beyond.1)
  have eB : fB = fmB := by
    show (r₁.forms.find? _).getD _ = fmB
    unfold Record.formOfNode at hfoB; rw [hfoB]; rfl
  have eY : fρ = fmY := by
    show (r₁.forms.find? _).getD _ = fmY
    unfold Record.formOfNode at hfoY; rw [hfoY]; rfl
  have hmB : fB ∈ r₁.forms := by rw [eB]; exact List.mem_of_find?_eq_some hfoB
  have hmY : fρ ∈ r₁.forms := by rw [eY]; exact List.mem_of_find?_eq_some hfoY
  have hcB : Record.faceContent r₁ (r₁.wlpBigonIdx d) = fB.node := by
    unfold Record.faceContent; rw [hFl.bigonIdx_eq, eB, hnB]
  have hcY : Record.faceContent r₁ (r₁.wlpBeyondIdx d) = fρ.node := by
    unfold Record.faceContent; rw [hFl.beyondIdx_eq, eY, hnY]
  have hbB : fB.map < r₁.exprs.length ∧ fB.node < r₁.exprs.length :=
    ⟨(hFsl fB hmB).2.1, (hFsl fB hmB).1⟩
  have hbY : fρ.map < r₁.exprs.length ∧ fρ.node < r₁.exprs.length :=
    ⟨(hFsl fρ hmY).2.1, (hFsl fρ hmY).1⟩
  -- the emitted vector
  obtain ⟨extL, hbL, HL⟩ := Record.leafRun_formAtX (Cat := Cat) ops cT r₁ d hbB
  set L := r₁.leafRun ops cT d with hL
  set s₀ : Record := r₁.wlpS₀ (leafEmission ops cT dT) d with hs₀
  obtain ⟨mL, hmL⟩ := extL.program
  obtain ⟨eL, heL⟩ := extL.exprs
  have hs₀p : s₀.program = L.1.program := by
    show r₁.program ++ (L.1.program.drop r₁.program.length) = _
    rw [hmL, List.drop_left]
  have hs₀e : s₀.exprs = L.1.exprs := by
    show r₁.exprs ++ (L.1.exprs.drop r₁.exprs.length) = _
    rw [heL, List.drop_left]
  have extLs : L.1.Extends s₀ := ⟨⟨[], by rw [hs₀p, List.append_nil]⟩, ⟨[], by rw [hs₀e, List.append_nil]⟩⟩
  have extr₁s : r₁.Extends s₀ := extL.trans_mg extLs
  have hsl : s₀.exprs.length = L.1.exprs.length := by rw [hs₀e]
  -- the stages of the content of the face beyond
  set preL := (r₁.wlpPre d).map r₁.wlpItemPair with hpreL
  set x₁ := wlpRotStep ops s₀ fρ preL with hx₁
  have S1 : WFormStage Cat K (s₀, fρ) x₁ :=
    wlpRotStep_stage ops s₀ fρ ⟨by have := extr₁s.length_le; omega, by have := extr₁s.length_le; omega⟩ preL
  have hbE₁ : L.2.map < x₁.1.exprs.length ∧ L.2.node < x₁.1.exprs.length := by
    have := S1.ext.length_le; simp only at this; omega
  obtain ⟨extJ, hbJ, HJ⟩ := wlpJuxtStep_stage (Cat := Cat) (K := K) ops x₁.1 L.2 x₁.2 hbE₁ S1.below
  set x₂ := wlpJuxtStep ops x₁.1 L.2 x₁.2 with hx₂
  set pos := itemsLetters s₀.program new with hpos
  set x₃ := wlpCloseStep x₂.1 x₂.2 pos U with hx₃
  set sufL := (new ++ r₁.wlpSuf d U).map r₁.wlpItemPair with hsufL
  set x := wlpRotStep ops x₃.1 x₃.2 sufL with hx
  have S3 := wlpCloseStep_stage (Cat := Cat) (K := K) x₂.1 x₂.2 hbJ pos U
  have S34 : WFormStage Cat K x₂ x := S3.trans (wlpRotStep_stage ops x₃.1 x₃.2 S3.below sufL)
  have hxc : wlpContent ops (leafEmission ops cT dT) r₁ d U new = x := rfl
  rw [hxc] at hRp hRe hRf hRfc
  -- the records
  have hxr : x.1.Extends (wlpDead r₁ d R) :=
    ⟨⟨[], by rw [List.append_nil]; exact hRp⟩, ⟨[], by rw [List.append_nil]; exact hRe⟩⟩
  have hext' : r₁.Extends (wlpDead r₁ d R) :=
    extr₁s.trans_mg (S1.ext.trans_mg (extJ.trans_mg (S34.ext.trans_mg hxr)))
  set R₀ := (wlpDead r₁ d R).readAll with hR₀
  have hxR₀ : x.1.Extends R₀ := Record.extends_readAll hxr
  have hE₀ : Record.ExpOK Cat K R₀ := ⟨hWL _, hOW _, hS'.typed, hcov'⟩
  have hposR : ∀ q < (wlpDead r₁ d R).program.length,
      0 < ((Cat.plusProgram (wlpDead r₁ d R).program).word (Cat.flatAddr (wlpDead r₁ d R).program q)).length :=
    Record.flatWord_pos hSp hS'.programOn hS'.wordsNonempty
  have hX₀ : Record.ExpOKP Cat K R₀ := ⟨hE₀, fun q hq _ => hposR q hq⟩
  have RA : Record.RotRunsAt Cat K R₀ := Record.rotRunsAt_holds hX₀ htr hrsR hnil happ
  have GA : Record.GatherRunsAt Cat K R₀ := Record.gatherRunsAt_of hinj htr hE₀ (fun q hq _ => hposR q hq) hcolW
  have hNS : ∀ c, Record.NoShOcc Cat K R₀ c := Record.readAll_noShOcc _
  have hE' : ∀ e ∈ r₁.exprs, e.NodesBelow (wlpDead r₁ d R).program.length := fun e he =>
    ENode.nodesBelow_mono hext'.programLength_le e (hS.exprsBelow e he)
  intro fm hfm f hf hc
  have hfm' : fm ∈ R.forms := hfm
  rw [hRf] at hfm'
  rcases List.mem_append.mp hfm' with hold | hnew
  · -- an old form
    have hm : fm ∈ r₁.forms := (List.mem_filter.mp hold).1
    obtain ⟨hnl, hml, -⟩ := hFsl fm hm
    have hfR : (wlpDead r₁ d R).faces.getD f ([], [], 0) ∈ R.faces := by
      rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem hf
    obtain ⟨g₀, hg₀, hcg⟩ := hRfc _ hfR
    have hcf : Record.faceContent (wlpDead r₁ d R) f = ((wlpDead r₁ d R).faces.getD f ([], [], 0)).2.2 := rfl
    rcases hcg with hcg | hcg
    · obtain ⟨f₀, hf₀, hc₀⟩ := face_of_mem_faces hg₀
      have hc₀' : Record.faceContent r₁ f₀ = fm.node := by rw [hc₀, ← hcg, ← hcf, hc]
      obtain ⟨b, fw, bb, bf, nm, nc, Hf⟩ := hP.forms fm hm f₀ hf₀ hc₀'
      have hno := noOcc_shared_ext hCat hNew hK hS.growInv hP.covered hext' hP.runs hf₀ (by rw [hc₀']; exact hnl)
      rw [hc₀'] at hno
      have X := formRunsX_lift_shared htr hCat hNew hK hS.growInv hP.covered hext' hS'.backward hE' hml hnl
        (fun q h1 _ => hno q h1)
        (fun q h1 _ p y hy => hW'.sharedNoOcc q (Record.sharedLeaf_lt h1) h1 p (.content f y) ⟨hf, by rw [hc]; exact hy⟩)
        (fun q hq _ => hposR q hq) (formRunsX_of_formRunsE Hf)
      exact ⟨b, fw, bb, bf, nm, nc, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
        (codes_lift hCat hK hS.growInv hP.covered hext' hml Hf.codes)
        (codesOther_of_belowSep htr hcov' hS'.belowSep hfm)⟩
    · exfalso
      have h1 : fm.node = x.2.node := by rw [← hc, hcf, hcg]
      have h2 := S34.nodeLe
      have h3 : x₂.2.node = x₁.1.exprs.length + 4 := rfl
      have h4 := S1.ext.length_le
      have h5 := extr₁s.length_le
      simp only at h2 h4 h5
      omega
  · -- the form of the new content
    rw [List.mem_singleton] at hnew
    subst hnew
    -- the two old forms on the record reading every node
    obtain ⟨XB, TB, NB, cB⟩ := Record.faceForm_formAtX_readAll htr hCat hNew hK hS hF H.tgtShape hP hext'
      hS'.backward hE' hposR hmB hiB hcB
    obtain ⟨XY, TY, NY, cY⟩ := Record.faceForm_formAtX_readAll htr hCat hNew hK hS hF H.tgtShape hP hext'
      hS'.backward hE' hposR hmY hiY hcY
    -- the extensions to the record reading every node
    have hRx₂ : x₂.1.Extends R₀ := S34.ext.trans_mg hxR₀
    have hRx₁ : x₁.1.Extends R₀ := extJ.trans_mg hRx₂
    have hRs₀ : s₀.Extends R₀ := S1.ext.trans_mg hRx₁
    have hRL : L.1.Extends R₀ := extLs.trans_mg hRs₀
    -- the steps
    obtain ⟨XE, TE, WE, cE, nE, lE⟩ := HL R₀ hRL hE₀ (fun q hq _ => hposR q hq) RA hNS XB TB
    obtain ⟨X1, T1, W1, c1, n1, l1⟩ := (S1.runs R₀ hRx₁ hE₀ RA).2 XY TY (hNS _)
    obtain ⟨X2, T2, Wj, c2, nj, lj⟩ := (HJ R₀ hRx₂ hE₀ GA).2 XE X1 TE T1
    obtain ⟨X4, -, W4, c4, n4, l4⟩ := (S34.runs R₀ hxR₀ hE₀ RA).2 X2 T2 (hNS _)
    obtain ⟨-, b, fw, bb, bf, nm, nc, X⟩ := X4
    -- back to the record after the move
    have X' := formRunsX_congr_shared (r := R₀) (r' := wlpDead r₁ d R) X rfl
      (fun q hq => absurd hq (Record.readAll_notShared _ q))
      (fun q h1 _ p y hy => hW'.sharedNoOcc q (Record.sharedLeaf_lt h1) h1 p (.content f y) ⟨hf, by rw [hc]; exact hy⟩)
      (fun q hq _ => hposR q hq) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨b, fw, bb, bf, nm, nc, formRunsE_of_formRunsX X' rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) ?_
      (codesOther_of_belowSep htr hcov' hS'.belowSep hfm)⟩
    -- the codes of the new map
    refine (codesAt_nodup_iff _).mp ?_
    change (codesAt (Record.nodeTagged Cat K R₀ x.2.map) 0).Nodup
    rw [c4, c2, cE, c1, cB, cY]
    -- the bounds of the codes of the two old maps
    have lowB : ∀ y ∈ codesAt (Record.nodeTagged Cat K r₁ fB.map) 0, (legOfCode y).1 < r₁.exprs.length := by
      intro y hy
      rw [← markers_codes] at hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact markers_code_lt htr hP.covered _ e he
    have lowY : ∀ y ∈ codesAt (Record.nodeTagged Cat K r₁ fρ.map) 0, (legOfCode y).1 < r₁.exprs.length := by
      intro y hy
      rw [← markers_codes] at hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact markers_code_lt htr hP.covered _ e he
    -- the two old maps lie below disjoint lists of nodes
    have hcont : ∀ j (hj : j < r₁.faces.length), Record.faceContent r₁ j = (r₁.faces[j]'hj).2.2 := fun j hj => by
      unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hj]
    have hneBY : fB.map ≠ fρ.map := by
      intro heq
      have := List.inj_on_of_nodup_map hS.formsNodup.2 hmB hmY heq
      apply hFl.bigonIdx_ne
      have h' : (r₁.faces.map fun f => f.2.2)[r₁.wlpBigonIdx d]'(by simpa using hiB) =
          (r₁.faces.map fun f => f.2.2)[r₁.wlpBeyondIdx d]'(by simpa using hiY) := by
        simp only [List.getElem_map]
        rw [← hcont _ hiB, ← hcont _ hiY, hcB, hcY, this]
      exact (List.Nodup.getElem_inj_iff hS.contentsFree.1).mp h'
    have hp := (List.nodup_flatMap.mp hS.belowSep.2.1).2
    have : Std.Symm (Function.onFun List.Disjoint (r₁.below (r₁.exprs.length + 1))) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    have sepBY : ∀ y ∈ codesAt (Record.nodeTagged Cat K r₁ fB.map) 0,
        y ∉ codesAt (Record.nodeTagged Cat K r₁ fρ.map) 0 := by
      intro y hy hy'
      rw [← markers_codes] at hy hy'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e', he', he'e⟩ := List.mem_map.mp hy'
      have h₁ := markers_code_reach_len htr hP.covered fB.map e he
      have h₂ := markers_code_reach_len htr hP.covered fρ.map e' he'
      rw [he'e] at h₂
      exact hp.forall (List.mem_map_of_mem hmB) (List.mem_map_of_mem hmY) hneBY h₁ h₂
    -- the lengths
    have le₁ := extr₁s.length_le
    have le₂ := S1.ext.length_le
    have le₃ := extJ.length_le
    have hx₂l : x₂.1.exprs.length = x₁.1.exprs.length + 5 := by
      show (wlpJuxtStep ops x₁.1 L.2 x₁.2).1.exprs.length = _
      unfold wlpJuxtStep
      simp only [Record.pushExprs_length, juxtNodes, List.length_cons, List.length_append, List.length_nil]
    have nB : (codesAt (Record.nodeTagged Cat K r₁ fB.map) 0).Nodup := by rw [← cB]; exact NB
    have nY : (codesAt (Record.nodeTagged Cat K r₁ fρ.map) 0).Nodup := by rw [← cY]; exact NY
    simp only at lE l1 lj l4 le₁ le₂ le₃ hsl
    refine List.nodup_append.mpr ⟨n4, List.nodup_append.mpr ⟨nj, List.nodup_append.mpr
      ⟨List.nodup_append.mpr ⟨nE, nB, ?_⟩, List.nodup_append.mpr ⟨n1, nY, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha c hc' hac; have := (lE a ha).1; have := lowB c hc'; rw [hac] at *; omega
    · intro a ha c hc' hac; have := (l1 a ha).1; have := lowY c hc'; rw [hac] at *; omega
    · intro a ha c hc' hac
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hc' with hc' | hc'
      · have := (lE a ha).2; have := (l1 c hc').1; rw [hac] at *; omega
      · have := (lE a ha).1; have := lowY c hc'; rw [hac] at *; omega
      · have := lowB a ha; have := (l1 c hc').1; rw [hac] at *; omega
      · exact sepBY a ha (hac ▸ hc')
    · intro a ha c hc' hac
      have h₀ := lj a ha
      rcases List.mem_append.mp hc' with hc' | hc'
      · rcases List.mem_append.mp hc' with hc' | hc'
        · have := (lE c hc').2; rw [← hac] at this; omega
        · have := lowB c hc'; rw [← hac] at this; omega
      · rcases List.mem_append.mp hc' with hc' | hc'
        · have := (l1 c hc').2; rw [← hac] at this; omega
        · have := lowY c hc'; rw [← hac] at this; omega
    · intro a ha c hc' hac
      have h₀ := (l4 a ha).1
      rw [hx₂l] at h₀
      rcases List.mem_append.mp hc' with hc' | hc'
      · have := lj c hc'; rw [← hac] at this; omega
      rcases List.mem_append.mp hc' with hc' | hc'
      · rcases List.mem_append.mp hc' with hc' | hc'
        · have := (lE c hc').2; rw [← hac] at this; omega
        · have := lowB c hc'; rw [← hac] at this; omega
      · rcases List.mem_append.mp hc' with hc' | hc'
        · have := (l1 c hc').2; rw [← hac] at this; omega
        · have := lowY c hc'; rw [← hac] at this; omega

end Forms

end SymPlGH.Paper.Section14Record
