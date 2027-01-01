module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBRelist

/-!
# The passes of the clearing keep the occurrences of the old nodes (Lemma 14.39 (b))

Every pass at a place of the pass (`passRec_spot_occsKept`), the wrapped pass (`wrapPassRec_occsKept`), the pass at
the face of `i` either listing (`passAuto_occsKept`) and the first and last passes of the clearing
(`wbPassFirst_occsKept`, `wbPassLast_occsKept`) keep the occurrences of the old nodes (`Record.OccsKept`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Spot

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {r : Record} {k : ℕ}

/-- **Every pass at a place of the pass keeps the occurrences of the old nodes.** -/
theorem passRec_spot_occsKept (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    {c : ℕ} (hFs : r.FormsSoundOff K Kt c) (hc : (r.passCupFace k).2.2 ≠ c)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.passRec k) := by
  have hsh := (plusInvCover_passRec_spot hF htr hCat hNew hK hdim PL M hWL hOW hS hs hcn hFs hc hform hkW hP).2
  obtain ⟨⟨more, hm⟩, -⟩ := passRec_extends hS hs
  refine Record.OccsKept.of_occBack ⟨more, hm.symm⟩ ?_ fun q hq h => (hsh q hq).mpr h
  cases hfd : r.passFound k with
  | none =>
    have hf : r.passFresh k = true := by
      obtain ⟨-, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
      rw [hfr, hfd]; rfl
    have hSP := (passRec_stageInv_off hS hFs hs hc hK hdim PL M).1
    exact passRec_occBack_fresh hS hs hf hF htr hCat hNew hK (hWL _) (hOW _) hSP hform hkW hP
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    cases inv
    · exact passRec_occBack_pass hF htr hCat hNew hK hdim PL M hWL hOW hS hs hcn hFs hc hform hkW hfd hP
    · exact passRec_occBack_inv hF htr hCat hNew hK hdim PL M hWL hOW hS hs hcn hFs hc hform hkW hfd hP

/-- **The wrapped pass keeps the occurrences of the old nodes.** -/
theorem wrapPassRec_occsKept
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hS : StageInv K letters r) (hFs : r.FormsSound K Kt) {fi : ℕ} (hfi : fi < r.faces.length) {mid : List ℕ}
    (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k)
    (hc : ((r.relistPlain fi (r.wrapJ fi)).passCupFace k).2.2 ≠ r.exprs.length)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    (hkW : ∀ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hkf : k ∉ (r.faceGet fi).1) (hts : ExprsTgtShape r.exprs)
    (hrsR : (r.wrapPassRec k fi ops).RotSides) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.wrapPassRec k fi ops) := by
  obtain ⟨hf1, hfront, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  set r₁ := r.relistPlain fi (r.wrapJ fi) with hr₁
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hF₁ := relistPlain_formsSoundOff (j := r.wrapJ fi) hS hK hfi hFs
  have hfm : r.wrapOldForm fi ∈ r.forms ∧ (r.wrapOldForm fi).node = (r.faceGet fi).2.2 := by
    obtain ⟨g, hg, hgn⟩ := ((formsSound_iff K Kt r).mp hFs).2 _ (faceGet_mem hfi)
    have hsm : (r.forms.find? fun fm => decide (fm.node = (r.faceGet fi).2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨g, hg, by simpa using hgn⟩
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hsm
    have e : r.wrapOldForm fi = g' := by
      simp only [Record.wrapOldForm, Record.formOfNode, hg', Option.getD_some]
    rw [e]
    exact ⟨List.mem_of_find?_eq_some hg', by simpa using List.find?_some hg'⟩
  have hsound : r.FormSoundAt K Kt (r.wrapOldForm fi) := ((formsSound_iff K Kt r).mp hFs).1 _ hfm.1
  obtain ⟨T₁, T₂, hG₁, hT₁⟩ := relistPlain_ghost hS hK hfi hj hfm.1 hfm.2 hsound
  -- the plain relisting and the pass
  have hP₁ := plusInvCover_relistPlain htr hCat hNew hK (hWL _) (hOW _) hS hfi hj hP
  have hform₁ : ∃ fm ∈ r₁.forms, fm.node = (r₁.passCupFace k).2.2 := hF₁.2 _ (passCupFace_mem hs₁.face_k).1 hc
  obtain ⟨hP₂, hsh₂⟩ := plusInvCover_passRec_spot hF htr hCat hNew hK hdim PL M hWL hOW hS₁ hs₁ hcn hF₁ hc hform₁
    hkW hP₁
  obtain ⟨hS₂, hF₂⟩ := passRec_stageInv_off hS₁ hF₁ hs₁ hc hK hdim PL M
  have hG₂ := passRec_ghost hS₁ hs₁ hF₁ hc hK hG₁
  obtain ⟨⟨m₁, hm₁⟩, hBy, hY, hYw, -⟩ := passWy_facts hS₁ hs₁
  obtain ⟨⟨m₂, hm₂, -, -⟩, -⟩ := passCrossing_facts (K' := r₁.keyBound) (found := r₁.passFound k)
    hBy hY (fun κ p inv h => by
      obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS₁ h
      rw [hm₁, List.length_append]; omega)
  have hws : (r₁.passRec k).program = (r₁.passWy k).1 ++ m₂ := by
    rw [passRec_program hs₁.fz_ne]
    show (r₁.passPc k).1 = _
    rw [Record.passPc, hm₂]
  have hwy : r₁.passWy k = r.passWy k := rfl
  have hw_lt : (r.passWy k).2 < (r₁.passRec k).program.length := by
    rw [hws]; exact Nat.lt_of_lt_of_le hY (by rw [List.length_append]; exact Nat.le_add_right _ _)
  have hw_word : (r₁.passRec k).program.word (r.passWy k).2 = piecesWord r.program (intervalPieces (r.passFz k)) := by
    rw [hws, ← hwy, WordProgram.word_append _ _ hY, hYw]; rfl
  obtain ⟨m₃, hm₃⟩ : ∃ more, (r₁.passRec k).program = r.program ++ more :=
    ⟨m₁ ++ m₂, by rw [hws, hm₁, List.append_assoc]; rfl⟩
  have hmem₁ : r.relistFace fi (r.wrapJ fi) r.exprs.length ∈ r₁.faces := by
    rw [hr₁, relistPlain_faces]
    exact List.mem_iff_getElem.mpr ⟨fi, by simpa using hfi, by simp⟩
  have haf₁ : r₁.passA k ∈ (r.relistFace fi (r.wrapJ fi) r.exprs.length).1 := by
    rw [hf1]; exact List.mem_cons_self
  have hpre := stretch_prefix hS₁ hmem₁ haf₁
  rw [passR_a hs₁, stretchItems_lk] at hpre
  change r.passMoved k <+: faceItems (r.relistFace fi (r.wrapJ fi) r.exprs.length) (r.passA k) at hpre
  have hpre' := hpre
  rw [← hfront] at hpre
  set X := (r.relistFront fi (r.wrapJ fi)).drop (r.passMoved k).length with hX
  have hsplit : r.relistFront fi (r.wrapJ fi) = r.passMoved k ++ X := by
    obtain ⟨t, ht⟩ := hpre
    rw [hX, ← ht]
    simp
  have hXmem : ∀ it ∈ X, it ∈ r.allItems := by
    intro it hit
    have hit' : it ∈ r.relistFront fi (r.wrapJ fi) := by rw [hsplit]; exact List.mem_append_right _ hit
    unfold Record.relistFront at hit'
    obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hit'
    refine List.mem_flatMap.mpr ⟨r.faceGet fi, faceGet_mem hfi, List.mem_flatten.mpr ⟨l, ?_, hitl⟩⟩
    exact List.mem_of_mem_drop (List.mem_reverse.mp hl)
  have hxs : ∀ x ∈ r.wrapXs k fi, x.1 < (r₁.passRec k).program.length := by
    intro x hx
    simp only [Record.wrapXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
    have := stage_item_node_lt hS it (hXmem it (by rw [hX]; exact hit))
    rw [hm₃, List.length_append]
    simp only [Record.wlpItemPair]; omega
  obtain ⟨⟨m₄, hm₄⟩, hB₄, hp₄, hpw₄, hne₄, hon₄, -⟩ :=
    frontDual_spec hS₂.backward hw_lt hS₂.wordsNonempty hS₂.programOn (r.wrapXs k fi) hxs
  have hfd : r.wrapFd k fi = frontDual (r₁.passRec k).program (r.passWy k).2 (r.wrapXs k fi) := rfl
  set more := (r.wrapFd k fi).1.drop (r₁.passRec k).program.length with hmore
  have hprog : (r₁.passRec k).program ++ more = (r.wrapFd k fi).1 := by
    rw [hmore, hfd, hm₄, List.drop_left]
  set s := (r₁.passRec k).pushWords more with hs
  have hsp : s.program = (r.wrapFd k fi).1 := hprog
  have hG₃ := pushWords_ghost (more := more) hS₂ hK hG₂
  have hp : (r.wrapFd k fi).2 < s.program.length := by rw [hsp, hfd]; exact hp₄
  have hw : s.program.word (r.wrapFd k fi).2 = WordNode.dualWord (itemsWord s.program T₁) := by
    have hin : ∀ it ∈ T₁, it.InProgram r.program := fun it hit => hG₁.inProgram it (List.mem_append_left _ hit)
    rw [show s.program = r.program ++ (m₃ ++ more) by rw [hsp, ← hprog, hm₃, List.append_assoc],
      itemsWord_append_prog _ _ _ hin, ← List.append_assoc, ← hm₃, hprog, hfd, hpw₄, hT₁, hsplit,
      List.flatMap_append, piecesWord_eq_itemsString, Record.wrapXs, itemsString_dual_wb,
      hw_word, hm₃, itemsString_append_prog_wb]
    · rw [itemsString_wlpItemPair_wb, dualWord_append']
      congr 2
      rw [← flatten_map_pieceWord, ← passMoved_itemWord hS, List.flatMap_def]
    · intro x hx
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      exact stage_item_node_lt hS it (hXmem it hit)
  obtain ⟨hS₃, hSS, -⟩ := wrapPassRec_spec ops hrot hdim PL M hbank hS hFs hK hfi hwrap hs₁ hc
  have hGrow : Record.ProgGrow (r₁.passRec k) s := ⟨⟨more, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hP₃ := plusInvCover_extend hCat hNew hK hS₂.growInv hGrow hP₂
  have E : Record.ExtOK Cat K (r₁.passRec k) s := ⟨hCat, hNew, hK, hS₂.growInv, hP₂.1.covered, hGrow⟩
  have hR : r.wrapPassRec k fi ops = s.wrapFix ops (r.wrapOldForm fi) r.exprs.length (r.wrapFd k fi).2 := rfl
  rw [hR] at hSS hrsR ⊢
  set R := s.wrapFix ops (r.wrapOldForm fi) r.exprs.length (r.wrapFd k fi).2 with hRdef
  -- the items after the pass
  have hkey₁ : ∀ it ∈ faceItems (r.relistFace fi (r.wrapJ fi) r.exprs.length) (r₁.passA k),
      it.key ≠ r₁.passKey k := by
    intro it hit
    obtain ⟨-, -, -, -, -, -, -, hfr, hkey, hk'⟩ := passWs_facts hS₁ hs₁
    cases hfd' : r₁.passFound k with
    | none =>
      rw [hk' hfd']
      exact Nat.ne_of_lt (key_lt_of_faceItems hS₁ hmem₁ haf₁ hit)
    | some y =>
      obtain ⟨κ, p, inv⟩ := y
      rw [hkey κ p inv hfd']
      have hbk : r₁.passA k ≠ r₁.passB k := passA_ne_b hS₁ hs₁
      exact (keys_of_ne hS₁ hs₁ hfd' hmem₁ haf₁ hbk hs₁.a_ne it hit).1
  have hitemA : ∀ it ∈ faceItems (r.relistFace fi (r.wrapJ fi) r.exprs.length) (r₁.passA k),
      it.node ∈ Record.itemNodes s := by
    intro it hit
    have h1 : it ∈ r₁.allItems := by
      rw [allItems_eq_faceDarts hS₁]
      exact List.mem_flatMap.mpr ⟨(_, _), mem_faceDarts hmem₁ haf₁, hit⟩
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (mem_passRec_allItems hS₁ hs₁ h1 (hkey₁ it hit))))
  -- the node of the string reaches letters below items after the pass
  have hpR : ∀ q c o, s.program.getD q .empty = .letter c o → ProgReach s.program (r.wrapFd k fi).2 q →
      ∃ x ∈ Record.itemNodes s, ProgReach s.program x q := by
    intro q c o hq hRq
    rcases frontDual_letter_reach (ws' := s.program) ⟨[], by rw [hsp, hfd, List.append_nil]⟩ hq (by rw [← hfd]; exact hRq)
      with hRw | ⟨x, hx, hxR⟩
    · obtain ⟨x, hx, hxR⟩ := writePieces_letter_reach (ws₀ := r.program) hs₁.pieces_ne
        ⟨m₂ ++ more, by rw [hsp, ← hprog, hws, List.append_assoc]; rfl⟩ hq hRw
      rw [passPieces_items hS₁ hs₁] at hx
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      exact ⟨it.node, hitemA it (hpre'.subset hit), hxR⟩
    · simp only [Record.wrapXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
      refine ⟨it.node, hitemA it ?_, by simpa [Record.wlpItemPair] using hxR⟩
      show it ∈ faceItems _ (r.passA k)
      rw [← hfront, hsplit]; exact List.mem_append_right _ hit
  -- the form set aside
  have hExt : r.Extends R := ⟨⟨m₃ ++ more, by rw [hRdef]; show s.program = _; rw [hsp, ← hprog, hm₃, List.append_assoc]⟩,
    ⟨((r₁.passRec k).exprs.drop r.exprs.length) ++ wrapNodes ops s (r.wrapOldForm fi) (r.wrapFd k fi).2, by
      obtain ⟨-, ⟨new, hnew⟩⟩ := passRec_extends hS₁ hs₁
      rw [hRdef]; show (r₁.passRec k).exprs ++ _ = _
      rw [hnew, relistPlain_exprs]; simp⟩⟩
  obtain ⟨src, tgt, hnl, hml⟩ := hS.formItems _ hfm.1
  have hnlt := lt_of_exprLegs_some hnl
  have hmlt := lt_of_exprLegs_some hml
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.1.forms _ hfm.1 fi hfi (by rw [hfm.2]; rfl)
  have hsh : ∀ q < r.program.length, Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q := fun q hq =>
    (wrapFix_shared ops hpR q).trans ((E.shared (by rw [hm₃, List.length_append]; omega)).trans
      ((hsh₂ q hq).trans (relistPlain_shared hfi hj q)))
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
  have hnf : ∃ f < s.faces.length, Record.faceContent s f = r.exprs.length := by
    have hfi₁ : fi < r₁.faces.length := by rw [hr₁, relistPlain_faces, List.length_set]; exact hfi
    refine ⟨fi, by show fi < (r₁.passRec k).faces.length; rw [passRec_faces hs₁.fz_ne, List.length_map]; exact hfi₁, ?_⟩
    show ((r₁.passRec k).faces.getD fi ([], [], 0)).2.2 = _
    rw [passRec_faces hs₁.fz_ne, getD_faces_map _ fi hfi₁]
    have hget : r₁.faces.getD fi ([], [], 0) = r.relistFace fi (r.wrapJ fi) r.exprs.length := by
      rw [hr₁, relistPlain_faces, List.getD_eq_getElem?_getD, List.getElem?_set_self hfi]; rfl
    rw [hget]
    have hk₁ : k ∉ (r.relistFace fi (r.wrapJ fi) r.exprs.length).1 := by
      intro h; apply hkf
      exact (List.mem_rotate).mp h
    simp only [hk₁, ite_false]; rfl
  exact (relistPlain_occsKept htr hCat hNew hK (hWL _) (hOW _) hS hfi hj hP).trans
    ((passRec_spot_occsKept hF htr hCat hNew hK hdim PL M hWL hOW hS₁ hs₁ hcn hF₁ hc hform₁ hkW hP₁).trans
      (E.occsKept.trans (wrapFix_occsKept ops htr hCat hNew hK hWL hOW hrc hSp hnil happ hS₃ hSS hG₃ hp hw hnf hpR
        hrsR hX hcodes hT hP₃)))

end Spot

section Auto

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}

/-- **The pass at the face of `i`, either listing, keeps the occurrences of the old nodes.** -/
theorem passAuto_occsKept
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀])
    (hb : (s.canon Kt).black k = true) (hne : (s.canon Kt).S.right k ≠ (s.canon Kt).S.left k)
    (hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs)
    (hwc : intervalWord Kt ((s.canon Kt).fringes ((s.canon Kt).S.left k)) ≠ []) {v : VRec Dt}
    (hv : v ∈ (s.canon Kt).verts) (hl : (s.canon Kt).cname k ∈ v.tree.leaves)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.passAuto ops (e k).val i) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcn := spot_corner_once hD hu.leaves_nodup hb hv hl
  have hab : r.passA (e k).val ≠ r.passB (e k).val := by
    intro h
    have hnd := face_nodup hS (faceGet_mem hfi)
    rcases hdisk with h' | h' <;> rw [h', h] at hnd <;> simp at hnd
  by_cases hlin : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val)
  · -- the plain pass
    have hdl : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] := by
      rcases hdisk with h' | h'
      · exact h'
      · rw [h'] at hlin; simp at hlin; exact absurd hlin.symm hab
    have hspot := passSpot_of_state hD hu hS hb hne hfrc hwc hv hl
      ⟨_, faceGet_mem hfi, [], [], by rw [hdl]; rfl⟩
    have he : r.passAuto ops (e k).val i = r.passRec (e k).val := by
      simp only [Record.passAuto, hlin, ite_true]
    rw [he]
    obtain ⟨hcf, hkc⟩ := passCupFace_mem hspot.face_k
    have hc : (r.passCupFace (e k).val).2.2 ≠ r.exprs.length := Nat.ne_of_lt (content_lt_of_stage hS hcf)
    have hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace (e k).val).2.2 := hFs.2 _ hcf
    have hkW : ∀ f ∈ r.faces, r.passA (e k).val ∈ f.1 → (e k).val ∉ f.1 := by
      intro f hf ha
      have e' := face_unique hS hf (faceGet_mem hfi) ha (by rw [hdl]; simp)
      rw [e']; exact hk
    exact passRec_spot_occsKept hF htr hCat hNew hK hdim PL M hWL hOW hS hspot hcn (hFs.off _) hc hform hkW hP
  · -- the wrapped pass
    have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
      rcases hdisk with h' | h'
      · rw [h'] at hlin; simp at hlin
      · rw [h']; rfl
    obtain ⟨hf1, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
    have hD₁ := relistPlain_denotesE hS hK hfi hj hD
    have hS₁ := relistPlain_stageInv hS hK hfi hj
    have hspot := passSpot_of_state hD₁ hu hS₁ hb hne hfrc hwc hv hl (wrap_face_a hS hfi hdw)
    have he : r.passAuto ops (e k).val i = r.wrapPassRec (e k).val (r.diskIdx i) ops := by
      simp only [Record.passAuto, hlin, ite_false]
    have hrsR : (r.wrapPassRec (e k).val (r.diskIdx i) ops).RotSides := by
      rw [← he]; exact (Record.passAuto_rotGrow ops hrot r _ i).2 hrs
    rw [he]
    have hk₁ : (e k).val ∉ (r.relistFace (r.diskIdx i) (r.wrapJ (r.diskIdx i)) r.exprs.length).1 := by
      intro h; exact hk ((List.mem_rotate).mp h)
    have hmem₁ : r.relistFace (r.diskIdx i) (r.wrapJ (r.diskIdx i)) r.exprs.length ∈
        (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces := by
      rw [relistPlain_faces]
      exact List.mem_iff_getElem.mpr ⟨r.diskIdx i, by simpa using hfi, by simp⟩
    obtain ⟨hcf, hkc⟩ := passCupFace_mem hspot.face_k
    have hc : ((r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).passCupFace (e k).val).2.2 ≠ r.exprs.length := by
      rcases mem_relistPlain_faces hcf with h | ⟨j', hj', -, h⟩
      · rw [h] at hkc; exact absurd hkc hk₁
      · have := content_lt_of_stage hS (List.getElem_mem hj'); rw [h] at this; exact Nat.ne_of_lt this
    have hkW : ∀ f ∈ (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces,
        r.passA (e k).val ∈ f.1 → (e k).val ∉ f.1 := by
      intro f hf ha
      have e' := face_unique hS₁ hf hmem₁ ha (by rw [hf1]; simp)
      rw [e']; exact hk₁
    exact wrapPassRec_occsKept ops hrot hdim PL M hbank hF htr hCat hNew hK hWL hOW hrc hSp hnil happ hS hFs
      hfi hdw hspot hc hcn hkW hk hts hrsR hP

end Auto


section Steps

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ} {pre post : List (VRec Dt)} {ds₀ : List Dt}

theorem wbPassFirst_occsKept (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hSP : r.StretchPieces) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.wbPassFirst ops (e k).val i) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcf := canon_fringes_pass (Kt := Kt) hfr
  by_cases hz : r.passFz (e k).val = []
  · have he : r.wbPassFirst ops (e k).val i = r := if_pos hz
    rw [he]; exact Record.OccsKept.refl r
  · have he : r.wbPassFirst ops (e k).val i = r.passAuto ops (e k).val i := if_neg hz
    rw [he]
    have hwc := intervalWord_ne_of_passFz hD hu hS hSP hz
    have hkm := inv.cname_mark k dat.black
    have hv : (⟨r₀, ds, T.stripMarks.gclean⟩ : VRec Dt) ∈ (s.canon Kt).verts := by
      rw [canon_verts_pass (Kt := Kt) dat]; exact List.mem_append_right _ List.mem_cons_self
    have hl : (s.canon Kt).cname k ∈ (T.stripMarks.gclean).leaves := by
      have hl := dat.leaf_k (inv.passNorm k)
      change s.cname k ∈ T.leaves at hl
      show s.cname k ∈ _
      rw [CTree.leaves_gclean]
      exact CTree.mem_leaves_stripMarks_of_ne hkm.1 hkm.2 hl
    have hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
        f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs := fun f hf => by
      obtain ⟨-, h₁, h₂, -⟩ := hu.fringe_ok _ f hf
      exact ⟨h₁, h₂⟩
    exact passAuto_occsKept ops hrot hdim PL M hbank hF htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hFs hK
      inv hsup hp dat.black (dat.a_ne_b (inv.passNorm k)) hfrc hwc hv hl i hfi hdisk hk hts hrs hP

/-- **The last pass at the face of `i` keeps the occurrences of the old nodes.** -/
theorem wbPassLast_occsKept (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hSP : r.StretchPieces) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.wbPassLast ops (e k).val i) := by
  by_cases hz : r.passFz (e k).val = []
  · by_cases hlin : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val)
    · have he : r.wbPassLast ops (e k).val i = r := by
        simp only [Record.wbPassLast, hz, hlin, if_true]
      rw [he]; exact Record.OccsKept.refl r
    · have he : r.wbPassLast ops (e k).val i =
          r.relistAuto ops (r.diskIdx i) (r.wrapJ (r.diskIdx i)) := by
        simp only [Record.wbPassLast, hz, hlin, if_true, if_false]
      rw [he]
      have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
        rcases hdisk with h' | h'
        · rw [h'] at hlin; simp at hlin
        · rw [h']; rfl
      obtain ⟨-, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
      unfold Record.relistAuto
      split
      · next hA => exact relistKeep_occsKept hfi hj hA hP
      · next hA =>
        exact relistFix_occsKept ops hrot hdim PL M hbank htr hCat hNew hK hWL hOW hrc hSp hnil happ
          hS hFs hfi hj hA hts hrs hP
  · have he : r.wbPassLast ops (e k).val i = r.wbPassFirst ops (e k).val i := by
      simp only [Record.wbPassLast, Record.wbPassFirst, hz, if_false]
    rw [he]
    exact wbPassFirst_occsKept ops hrot hdim PL M hbank hF htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hFs hSP
      hK laws inv hsup hp dat hfr i hfi hdisk hk hts hrs hP

end Steps


end SymPlGH.Paper.Section14Record
