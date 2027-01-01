module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormInv
public import SymPlGH.Paper.Section14RecordPlusRunsFormShared
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesFaces
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvContents
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf

/-!
# The start of the pipeline of the shaded doubled leaf on the stored forms (Lemma 14.22, proof of Lemma 14.23)

The record with the program of the normal forms (`Record.slGrow`) keeps the invariants of a growing record
(`Record.slGrow_growInv`). A leaf that is shared at a record with an extended program and the old expressions occurs
in no content of a face of the old record on the expansions of an extension `R` (`noOcc_shared_ext`): an old shared
leaf by the runs of the diagram, a new node since the old expressions do not reach it. The targets of the contents of
the faces are nodes of the program (`tgtNodesAt_content`). So the stored form of the content of the face `W` across
the leaf, which exists since the forms are sound, keeps on the expansions of every extension of the record with the
program of the normal forms the runs of its map against its node, the target items of its node nodes, and the codes
of the markers of its map distinct and naming old nodes (`sl_start_formInvAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The record with the program of the normal forms keeps the invariants of a growing record.** -/
theorem Record.slGrow_growInv (hK : K.DetachedLocal) {letters : List ℕ} {r : Record} (hI : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (d : ℕ) :
    Record.GrowInv K (r.slGrow d) := by
  obtain ⟨more, hm⟩ := Record.slProgram_extends hI d
  have hEs : r.Extends (r.slGrow d) := ⟨⟨more, hm⟩, ⟨[], by simp [Record.slGrow]⟩⟩
  have hS := hI.stageInv hon
  have hlen : r.program.length ≤ (r.slGrow d).program.length := hEs.programLength_le
  refine ⟨(Record.sl_norm_y hI d shadedKit₀ false).backward,
    wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hEs
      (fun i h1 h2 => absurd h2 (by simp only [Record.slGrow]; omega)),
    fun e he => ENode.nodesBelow_mono hlen e (hI.exprsBelow e he), hI.exprBackward,
    fun t ht => RTree.nodesBelow_mono hlen t (hI.treesBelow t ht), hI.itemsOfTrees,
    fun f hf => contentItems_extend hS hK hEs hf⟩

/-- **A leaf shared at a record with an extended program occurs in no content of an old face**, on the expansions
of an extension `R`, when the old record keeps the runs of its diagram. -/
theorem noOcc_shared_ext (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {r R : Record}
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
    have hco' : R.program.getD q .empty = .letter c o := hco
    rw [List.getD_eq_default _ _ (by omega)] at hco'; cases hco'
  by_cases hlt : q < r.program.length
  · have hshr := (E₁.shared hlt).mp hq
    have ha : Cat.flatAddr R.program q = extRen Cat r R (Cat.flatAddr r.program q) := by
      rw [← eR]; exact E₁.addr hlt
    rw [ha, ← eR, occLetter_progRename E₁.ren] at hx
    exact hW.sharedNoOcc q hlt hshr p (.content f x) ⟨hf, hx⟩
  · exact (E₁.newAbsent (not_lt.mp hlt) hql _).1 p x (by rw [eR]; exact hx)

theorem ENode.mem_refs_of_sideRefs_sl {e : ENode} {m : ℕ} (h : m ∈ e.sideRefs) : m ∈ e.refs := by
  cases e with
  | rotMap tR tL j k =>
    simp only [ENode.sideRefs, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  | _ => simp [ENode.sideRefs] at h

/-- **The target items of the content of a face are nodes of the program**, on every extension of a record of the
run whose expressions have the shape for their targets. -/
theorem tgtNodesAt_content (hK : K.DetachedLocal) {r R : Record} (hi : RunInv K r) (hs : ExprsTgtShape r.exprs)
    (hext : r.Extends R) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) : Record.TgtNodesAt K R f.2.2 := by
  obtain ⟨its, hl, -⟩ := hi.contentItems f hf
  have hc : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  have hnt : ∀ e, r.exprs[f.2.2]? = some e → e.isTransport = false := by
    intro e he
    cases ht : e.isTransport
    · rfl
    · have h1 := hs.transports _ e he ht
      obtain ⟨e', he', hm⟩ := List.mem_flatMap.mp h1
      exact absurd (List.mem_flatMap.mpr ⟨e', he', ENode.mem_refs_of_sideRefs_sl hm⟩) (hi.contentsFree.2 f hf)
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

section Face

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The face `W` across a shaded doubled leaf where the move applies is a face of the record.** -/
theorem sl_W_lt {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    Section14Record.faceOf r (r.graph.L d) < r.faces.length := by
  obtain ⟨y, -, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, -, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hfz : SymPlGH.Decision.Even.Open.facePerm st.S (st.S.right y) = st.S.left y := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hwR : st.C.faceColour (st.S.right y) = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have hwL : st.C.faceColour (st.S.left y) = false := by
    rw [← hfz, show SymPlGH.Decision.Even.Open.facePerm st.S (st.S.right y) =
      (st.S.left * st.S.right) (st.S.right y) from rfl, st.C.colourAtFace]; exact hwR
  have mL := white_mem_face hd hu hwL
  rw [eL, hyd] at mL
  exact faceOf_lt mL

end Face

/-! ## The stored form of the content of `W` -/

/-- A shared leaf is a node of the program. -/
theorem Record.sharedLeaf_lt {R : Record} {q : ℕ} (h : Record.SharedLeaf K R q) : q < R.program.length := by
  obtain ⟨⟨c, o, hco, -⟩, -⟩ := h
  by_contra hn
  rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco

/-- **The content of the face `W` has a stored form**, when the forms are sound. -/
theorem Record.slFormOf_W {Kt : OpenKit} {r : Record} {d : ℕ} (hF : r.FormsSound K Kt)
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    r.slW d ∈ r.faces ∧ r.slFormOf (r.slW d).2.2 ∈ r.forms ∧ (r.slFormOf (r.slW d).2.2).node = (r.slW d).2.2 := by
  have hWm : r.slW d ∈ r.faces := by
    unfold Record.slW; rw [List.getD_eq_getElem _ _ hiW]; exact List.getElem_mem hiW
  refine ⟨hWm, ?_⟩
  obtain ⟨g₀, hg₀, hg₀n⟩ := ((formsSound_iff K Kt r).mp hF).2 _ hWm
  unfold Record.slFormOf
  cases hfd : r.forms.find? (fun f => decide (f.node = (r.slW d).2.2)) with
  | none => exact absurd (List.find?_eq_none.mp hfd g₀ hg₀) (by simp [hg₀n])
  | some g =>
    refine ⟨List.mem_of_find?_eq_some hfd, ?_⟩
    have := List.find?_some hfd
    simpa using this

section Start

variable (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
include htr hCat hNew hK

/-- **The stored form of the content of the face `W` at the start of the pipeline** keeps, on the expansions of
every extension `R` of the record with the program of the normal forms in whose content no shared leaf occurs, the
runs of its map against its node, the target items of its node nodes, and the codes of the markers of its map
distinct and naming old nodes. -/
theorem sl_start_formInvAt {Kt : OpenKit} {letters : List ℕ} {r : Record} {d : ℕ} (hI : RunInv K r)
    (hF : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hs : ExprsTgtShape r.exprs) (hP : PlusInv Cat K (r.slGrow d))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) {R : Record} (hR : (r.slGrow d).Extends R)
    (hB' : Backward R.program)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (r.slW d).2.2)) :
    Record.FormInvAt Cat K R (r.slFormOf (r.slW d).2.2) 0 r.exprs.length := by
  have hG := Record.slGrow_growInv hK hI hon d
  obtain ⟨more, hm⟩ := Record.slProgram_extends hI d
  have hEs : r.Extends (r.slGrow d) := ⟨⟨more, hm⟩, ⟨[], by simp [Record.slGrow]⟩⟩
  have hrR : r.Extends R := slExt_trans hEs hR
  obtain ⟨hWm, hgm, hgn⟩ := Record.slFormOf_W hF hiW
  set g := r.slFormOf (r.slW d).2.2 with hg
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  obtain ⟨hnl, hml, -⟩ := hFsl g hgm
  have hcont : Record.faceContent (r.slGrow d) (Section14Record.faceOf r (r.graph.L d)) = g.node := by
    rw [hgn]; rfl
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.forms g hgm _ hiW hcont
  have hno := noOcc_shared_ext hCat hNew hK hG hP.covered hR hP.runs hiW (by rw [hcont]; exact hnl)
  rw [hcont] at hno
  have hE' : ∀ e ∈ (r.slGrow d).exprs, e.NodesBelow R.program.length := fun e he =>
    ENode.nodesBelow_mono hrR.programLength_le e (hI.exprsBelow e he)
  have X := formRunsX_lift_shared htr hCat hNew hK hG hP.covered hR hB' hE' hml hnl
    (fun q h1 _ => hno q h1) (fun q h1 _ => by rw [hgn]; exact hsh q h1) hpos (formRunsX_of_formRunsE H)
  obtain ⟨src, tgt, hln, hlm⟩ := hI.formItems g hgm
  have hlegs : ∀ j < r.exprs.length, R.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hrR hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  have hcodes := codesAt_lift hCat hK hG hP.covered hR hml
  refine ⟨⟨⟨src, tgt, by rw [hlegs _ hml, hlm], by rw [hlegs _ hnl, hln]⟩, _, _, _, _, _, _, X⟩, ?_, ?_, ?_⟩
  · rw [hgn]; exact tgtNodesAt_content hK hI hs hrR hWm
  · rw [hcodes]; exact (codesAt_nodup_iff _).mpr H.codes
  · intro x hx
    rw [hcodes, ← markers_codes] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.zero_le _, markers_code_lt htr hP.covered _ e he⟩

end Start

end SymPlGH.Paper.Section14Record
