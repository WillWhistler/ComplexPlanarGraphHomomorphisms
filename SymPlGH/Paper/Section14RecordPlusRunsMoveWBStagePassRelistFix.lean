module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassWrapFix
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClearSteps
public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp

/-!
# A face listed from another dart, with the form of its rotated content (Theorem 14.10, `Clearing`; Lemma 14.23)

The face `fi` listed from its `j`-th dart with the form of its rotated content (`Record.relistFix`): the relisted
record keeps the invariant of the expansion and the cover of the faces (`plusInvCover_relistPlain`), and so does the
record with the string of the dual of the items read first; the node of that string reaches only letters below the
nodes of the items read first (`writePieces_letter_reach`). The form set aside keeps the runs of its map against its
node, its codes and its target items in the record after the rotation (`formRunsX_lift_lt`, `codesAt_lift`,
`passTgtNodesAt_content`), so the rotated content gets a form with its runs (`plusInvCover_relistFix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem getD_append_of_ne {l m : WordProgram} {i : ℕ} {x : WordNode ℕ ℕ} (h : l.getD i .empty = x)
    (hx : x ≠ .empty) : (l ++ m).getD i .empty = x := by
  by_cases hi : i < l.length
  · rw [List.getD_append _ _ _ _ hi, h]
  · rw [List.getD_eq_default _ _ (by omega)] at h; exact absurd h.symm hx

/-- **A letter below the string of pieces lies below the node of a piece.** -/
theorem writePieces_letter_reach {ws ws₀ : WordProgram} {ps : List (ℕ × Bool)} (hne : ps ≠ [])
    (hext : ∃ more, ws = (writePieces ws₀ ps).1 ++ more) {q c : ℕ} {b : Bool} (hq : ws.getD q .empty = .letter c b)
    (hR : ProgReach ws (writePieces ws₀ ps).2 q) : ∃ x ∈ ps, ProgReach ws x.1 q := by
  rcases writePieces_reach hne hext q hR with ⟨a, b', hab⟩ | ⟨p, hp, hpR⟩
  · rw [hq] at hab; cases hab
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hjp : j < ps.length := by rw [length_pieceNodes] at hj; exact hj
    have hy : ((pieceNodes ws₀ ps)[j], ps[j]) ∈ (pieceNodes ws₀ ps).zip ps :=
      List.mem_iff_getElem.mpr ⟨j, by simp [length_pieceNodes, hjp], by simp⟩
    rcases pieceNodes_kinds ws₀ ps _ hy with ⟨-, he⟩ | ⟨-, -, hd⟩
    · exact ⟨ps[j], List.getElem_mem hjp, by simp only at he; rw [← he]; exact hpR⟩
    · have hd' : ws.getD (pieceNodes ws₀ ps)[j] .empty = .dual ps[j].1 := by
        obtain ⟨more, rfl⟩ := hext
        exact getD_append_of_ne hd (by simp)
      cases hpR with
      | refl => rw [hq] at hd'; cases hd'
      | catL he _ => rw [hd'] at he; cases he
      | catR he _ => rw [hd'] at he; cases he
      | dual he hR' => rw [hd'] at he; cases he; exact ⟨ps[j], List.getElem_mem hjp, hR'⟩

theorem passMemRefs_of_sideRefs {e : ENode} {m : ℕ} (h : m ∈ e.sideRefs) : m ∈ e.refs := by
  cases e with
  | rotMap tR tL j k =>
    simp only [ENode.sideRefs, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  | _ => simp [ENode.sideRefs] at h

/-- **The target items of a content are nodes** in every extended record, at a stage whose expressions have the
shape for their targets. -/
theorem passTgtNodesAt_content (hK : K.DetachedLocal) {r R : Record} (hi : StageInv K letters r)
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
      exact absurd (List.mem_flatMap.mpr ⟨e', he', passMemRefs_of_sideRefs hm⟩) (hi.contentsFree.2 f hf)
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

/-- The nodes of the items of the relisted record are those before. -/
theorem relistPlain_itemNodes {r : Record} {fi j : ℕ} (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (x : ℕ) : x ∈ Record.itemNodes (r.relistPlain fi j) ↔ x ∈ Record.itemNodes r := by
  have hperm : ((r.relistFace fi j r.exprs.length).2.1.flatten).Perm ((r.faces.getD fi ([], [], 0)).2.1.flatten) := by
    refine ((faceReading_perm _).symm.trans ?_).trans (faceReading_perm _)
    rw [relist_reading' hj, show r.faces.getD fi ([], [], 0) = r.faceGet fi from rfl, relist_reading hj]
    exact List.perm_append_comm
  have hall : (r.relistPlain fi j).allItems.Perm r.allItems := by
    show ((r.relistPlain fi j).faces.flatMap fun f => f.2.1.flatten).Perm (r.faces.flatMap fun f => f.2.1.flatten)
    rw [show (r.relistPlain fi j).faces = r.faces.set fi (r.relistFace fi j r.exprs.length) from rfl]
    refine flatMap_set_perm_rs (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) r.faces hfi ?_
    rw [← List.getD_eq_getElem _ ([], [], 0) hfi]; exact hperm
  unfold Record.itemNodes
  simp only [List.mem_append, List.mem_map, hall.mem_iff]; rfl

/-- **The relisted record has the shared leaves of `r`.** -/
theorem relistPlain_shared {r : Record} {fi j : ℕ} (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (q : ℕ) : Record.SharedLeaf K (r.relistPlain fi j) q ↔ Record.SharedLeaf K r q := by
  have hn := relistPlain_itemNodes hfi hj
  unfold Record.SharedLeaf Record.PortFree
  rw [show (r.relistPlain fi j).exprs = r.exprs ++ [r.relistNode fi j] from rfl, List.flatMap_append]
  simp only [Record.relistNode, List.flatMap_cons, List.flatMap_nil, ENode.portRoots, List.append_nil]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x hx => h2 x ((hn x).mpr hx)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x hx => h2 x ((hn x).mp hx)⟩

/-- **The rotated content with its form has the shared leaves before**, when the node of the string reaches only
letters below the nodes of items. -/
theorem wrapFix_shared
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {s : Record} {fm : BVForm} {n p : ℕ}
    (hpR : ∀ q c o, s.program.getD q .empty = .letter c o → ProgReach s.program p q →
      ∃ x ∈ Record.itemNodes s, ProgReach s.program x q) (q : ℕ) :
    Record.SharedLeaf K (s.wrapFix ops fm n p) q ↔ Record.SharedLeaf K s q := by
  have hroots : ∀ e : ENode, e ∈ wrapNodes ops s fm p → ∀ x ∈ e.portRoots, x = p := by
    intro e he x hx
    simp only [wrapNodes, rotateNodes, List.take, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · unfold rotSideNode at hx; split at hx <;> simpa [ENode.portRoots] using hx
    · unfold rotSideNode at hx; split at hx <;> simpa [ENode.portRoots] using hx
    · simp [ENode.portRoots] at hx
    · simp [ENode.portRoots] at hx
  unfold Record.SharedLeaf Record.PortFree
  rw [show (s.wrapFix ops fm n p).exprs = s.exprs ++ wrapNodes ops s fm p from rfl, List.flatMap_append]
  show (_ ∧ ∀ x ∈ Record.itemNodes s, ¬ ProgReach s.program x q) ↔ _
  constructor
  · rintro ⟨⟨c, o, h1, h2, h3⟩, h4⟩
    exact ⟨⟨c, o, h1, h2, fun x hx => h3 x (List.mem_append_left _ hx)⟩, h4⟩
  · rintro ⟨⟨c, o, h1, h2, h3⟩, h4⟩
    refine ⟨⟨c, o, h1, h2, fun x hx => ?_⟩, h4⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h3 x hx
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
      rw [hroots e he x hxe]
      intro hRp
      obtain ⟨y, hy, hyR⟩ := hpR q c o h1 hRp
      exact h4 y hy hyR

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {r : Record} {fi j : ℕ}

/-- **A face listed from another dart with the form of its rotated content keeps the invariant of the expansion and
the cover of the faces.** -/
theorem plusInvCover_relistFix
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hfi : fi < r.faces.length)
    (hj : j ≤ (r.faceGet fi).2.1.length) (hA : r.relistFront fi j ≠ []) (hts : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.relistFix ops fi j) ∧ FaceCover Cat K (r.relistFix ops fi j) := by
  obtain ⟨hS₃, hSS, -⟩ := relistFix_spec ops hrot hdim PL M hbank hS hF hK hfi hj hA
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hfm : r.wrapOldForm fi ∈ r.forms ∧ (r.wrapOldForm fi).node = (r.faceGet fi).2.2 := by
    obtain ⟨g, hg, hgn⟩ := ((formsSound_iff K Kt r).mp hF).2 _ (faceGet_mem hfi)
    have hsm : (r.forms.find? fun fm => decide (fm.node = (r.faceGet fi).2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨g, hg, by simpa using hgn⟩
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hsm
    have e : r.wrapOldForm fi = g' := by
      simp only [Record.wrapOldForm, Record.formOfNode, hg', Option.getD_some]
    rw [e]
    exact ⟨List.mem_of_find?_eq_some hg', by simpa using List.find?_some hg'⟩
  have hsound : r.FormSoundAt K Kt (r.wrapOldForm fi) := ((formsSound_iff K Kt r).mp hF).1 _ hfm.1
  obtain ⟨T₁, T₂, hG₁, hT₁⟩ := relistPlain_ghost hS hK hfi hj hfm.1 hfm.2 hsound
  have hfront : ∀ it ∈ r.relistFront fi j, it ∈ r.allItems := by
    intro it hit
    unfold Record.relistFront at hit
    obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hit
    exact List.mem_flatMap.mpr ⟨r.faceGet fi, faceGet_mem hfi,
      List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hitl⟩⟩
  have hxs : ∀ x ∈ r.relistXs fi j, x.1 < r.program.length := by
    intro x hx
    simp only [Record.relistXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
    simpa [Record.wlpItemPair] using stage_item_node_lt hS it (hfront it hit)
  have hxne : r.relistXs fi j ≠ [] := by
    simp only [Record.relistXs, wlpDualPairs, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact hA
  obtain ⟨⟨m₁, hm₁⟩, hB₁, hY, hYw, -⟩ := writePieces_spec hS.backward _ hxne hxs
  set W := writePieces r.program (r.relistXs fi j) with hW
  set mo := W.1.drop r.program.length with hmo
  have hprog : (r.relistPlain fi j).program ++ mo = W.1 := by
    show r.program ++ mo = W.1
    rw [hmo, hm₁, List.drop_left]
  set s := (r.relistPlain fi j).pushWords mo with hs
  have hsp : s.program = W.1 := hprog
  have hG₃ := pushWords_ghost (more := mo) hS₁ hK hG₁
  have hp : W.2 < s.program.length := by rw [hsp]; exact hY
  have hw : s.program.word W.2 = WordNode.dualWord (itemsWord s.program T₁) := by
    have hin : ∀ it ∈ T₁, it.InProgram r.program := fun it hit => hG₁.inProgram it (List.mem_append_left _ hit)
    rw [show s.program = r.program ++ m₁ by rw [hsp, hm₁], itemsWord_append_prog _ _ _ hin, ← hm₁, hYw, hT₁,
      piecesWord_eq_itemsString, Record.relistXs, itemsString_dual_wb, itemsString_wlpItemPair_wb]
  -- the plain relisting and the string
  have hP₁ := plusInvCover_relistPlain htr hCat hNew hK (hWL _) (hOW _) hS hfi hj hP
  have hGrow : Record.ProgGrow (r.relistPlain fi j) s := ⟨⟨mo, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hP₃ := plusInvCover_extend hCat hNew hK hS₁.growInv hGrow hP₁
  have E : Record.ExtOK Cat K (r.relistPlain fi j) s := ⟨hCat, hNew, hK, hS₁.growInv, hP₁.1.covered, hGrow⟩
  have hR : r.relistFix ops fi j = s.wrapFix ops (r.wrapOldForm fi) r.exprs.length W.2 := rfl
  rw [hR] at hSS ⊢
  set R := s.wrapFix ops (r.wrapOldForm fi) r.exprs.length W.2 with hRdef
  -- the node of the string reaches letters below the items read first
  have hpR : ∀ q c o, s.program.getD q .empty = .letter c o → ProgReach s.program W.2 q →
      ∃ x ∈ Record.itemNodes s, ProgReach s.program x q := by
    intro q c o hq hRq
    obtain ⟨x, hx, hxR⟩ := writePieces_letter_reach hxne ⟨[], by rw [hsp, List.append_nil]⟩ hq hRq
    simp only [Record.relistXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
    refine ⟨it.node, ?_, by simpa [Record.wlpItemPair] using hxR⟩
    show it.node ∈ Record.itemNodes (r.relistPlain fi j)
    rw [relistPlain_itemNodes hfi hj]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (hfront it hit)))
  -- the form set aside
  have hExt : r.Extends R := ⟨⟨mo, by rw [hRdef]; rfl⟩, ⟨[r.relistNode fi j] ++ wrapNodes ops s (r.wrapOldForm fi) W.2,
    by rw [hRdef]; simp [Record.wrapFix, hs, Record.pushWords, relistPlain_exprs]⟩⟩
  obtain ⟨src, tgt, hnl, hml⟩ := hS.formItems _ hfm.1
  have hnlt := lt_of_exprLegs_some hnl
  have hmlt := lt_of_exprLegs_some hml
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.1.forms _ hfm.1 fi hfi (by rw [hfm.2]; rfl)
  have hsh : ∀ q < r.program.length, Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q := fun q hq =>
    (wrapFix_shared ops hpR q).trans ((E.shared hq).trans (relistPlain_shared hfi hj q))
  have hX : Record.FormAtX Cat K R (r.wrapOldForm fi).map (r.wrapOldForm fi).node := by
    refine ⟨⟨src, tgt, ?_, ?_⟩, back, fwd, bBack, bFwd, NewM, NewC, formRunsX_lift_lt htr hCat hNew hK hS.growInv
      hP.1.covered hExt hSS.backward (fun e he => ENode.nodesBelow_mono hExt.programLength_le e (hS.exprsBelow e he))
      hsh hmlt hnlt (formRunsX_of_formRunsE H)⟩
    · rw [exprLegs_extend hK hExt hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hmlt, hml]
    · rw [exprLegs_extend hK hExt hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hnlt, hnl]
  have hcodes : (codesAt (Record.nodeTagged Cat K R (r.wrapOldForm fi).map) 0).Nodup := by
    rw [codesAt_lift hCat hK hS.growInv hP.1.covered hExt hmlt]; exact (codesAt_nodup_iff _).mpr H.codes
  have hT : Record.TgtNodesAt K R (r.wrapOldForm fi).node := by
    rw [hfm.2]; exact passTgtNodesAt_content hK hS hts hExt (faceGet_mem hfi)
  -- the sides of the rotation maps
  have hfrontLt : ∀ it ∈ r.relistFront fi j, it.node < r.program.length := fun it hit =>
    stage_item_node_lt hS it (hfront it hit)
  have hrsR : R.RotSides := by
    have h := (Record.relistAuto_rotGrow ops hrot r fi j hS.backward hfrontLt).2 hrs
    unfold Record.relistAuto at h
    rw [if_neg hA] at h
    exact h
  have hnf : ∃ f < s.faces.length, Record.faceContent s f = r.exprs.length := by
    refine ⟨fi, by show fi < (r.faces.set fi _).length; rw [List.length_set]; exact hfi, ?_⟩
    show ((r.faces.set fi (r.relistFace fi j r.exprs.length)).getD fi ([], [], 0)).2.2 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfi]; rfl
  exact plusInvCover_wrapFix ops htr hCat hNew hK hWL hOW hrc hSp hnil happ hS₃ hSS hG₃ hp hw hnf hpR hrsR hX
    hcodes hT hP₃

end SymPlGH.Paper.Section14Record
