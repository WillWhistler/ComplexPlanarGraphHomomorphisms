module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassRelistFix
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPass
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapGhostPass

/-!
# The wrapped pass of a deleted corner keeps the invariant of the expansion (Theorem 14.10, `Clearing`; Lemma 14.23)

The wrapped pass at `k` (`Record.wrapPassRec`) lists the face of `a`, `b` from `a` (`plusInvCover_relistPlain`),
passes the deleted corner (`plusInvCover_passRec_spot`, which keeps the shared leaves of the old nodes), writes the
dual of the string of the items of `a` after the moved stretch, and gives the rotated content its form
(`plusInvCover_wrapFix`). The node of that string reaches only letters below the nodes of the moved items and of the
items of `a`, which are items after the pass (`wrapFd_letter_reach`). So the wrapped pass keeps the invariant of the
expansion and the cover of the faces (`plusInvCover_wrapPassRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {r : Record} {k : ℕ}

/-- **A letter below the node for the dual of a string after `w`** lies below a piece or below `w`. -/
theorem frontDual_letter_reach {ws ws' : WordProgram} {w : ℕ} {xs : List (ℕ × Bool)}
    (hext : ∃ more, ws' = (frontDual ws w xs).1 ++ more) {q c : ℕ} {b : Bool} (hq : ws'.getD q .empty = .letter c b)
    (hR : ProgReach ws' (frontDual ws w xs).2 q) : ProgReach ws' w q ∨ ∃ x ∈ xs, ProgReach ws' x.1 q := by
  obtain ⟨more, rfl⟩ := hext
  cases xs with
  | nil =>
    have hd : ((frontDual ws w []).1 ++ more).getD (frontDual ws w []).2 .empty = .dual w := by
      simp [frontDual]
    cases hR with
    | refl => rw [hq] at hd; cases hd
    | catL he _ => rw [hd] at he; cases he
    | catR he _ => rw [hd] at he; cases he
    | dual he hR' => rw [hd] at he; cases he; exact .inl hR'
  | cons x xs =>
    set W := writePieces ws (x :: xs) with hW
    have hc : ((frontDual ws w (x :: xs)).1 ++ more).getD (frontDual ws w (x :: xs)).2 .empty =
        .cat W.2 W.1.length := by
      simp [frontDual, hW, List.getD_append]
    have hd : ((frontDual ws w (x :: xs)).1 ++ more).getD W.1.length .empty = .dual w := by
      simp [frontDual, hW, List.getD_append]
    cases hR with
    | refl => rw [hq] at hc; cases hc
    | dual he _ => rw [hc] at he; cases he
    | catL he hR' =>
      rw [hc] at he; cases he
      exact .inr (writePieces_letter_reach (List.cons_ne_nil _ _)
        ⟨[.dual w, .cat W.2 W.1.length] ++ more, by simp [frontDual, hW]⟩ hq hR')
    | catR he hR' =>
      rw [hc] at he; cases he
      cases hR' with
      | refl => rw [hq] at hd; cases hd
      | catL he' _ => rw [hd] at he'; cases he'
      | catR he' _ => rw [hd] at he'; cases he'
      | dual he' hR'' => rw [hd] at he'; cases he'; exact .inl hR''

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {r : Record} {k : ℕ}

/-- **An item of the record before a pass away from the key of the pass is an item after it.** -/
theorem mem_passRec_allItems (hS : StageInv K letters r) (hs : PassSpot r k) {it : RItem} (hit : it ∈ r.allItems)
    (hk : it.key ≠ r.passKey k) : it ∈ (r.passRec k).allItems :=
  (passRec_allItems_perm hS hs).mem_iff.mpr (List.mem_append_left _ (by
    rw [← passRel_of_key_ne (κ := r.passKey k) (p' := r.passNode k) hk]; exact List.mem_map_of_mem hit))

/-- **The wrapped pass keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_wrapPassRec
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
    PlusInv Cat K (r.wrapPassRec k fi ops) ∧ FaceCover Cat K (r.wrapPassRec k fi ops) := by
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
  exact plusInvCover_wrapFix ops htr hCat hNew hK hWL hOW hrc hSp hnil happ hS₃ hSS hG₃ hp hw hnf hpR hrsR hX
    hcodes hT hP₃

end SymPlGH.Paper.Section14Record
