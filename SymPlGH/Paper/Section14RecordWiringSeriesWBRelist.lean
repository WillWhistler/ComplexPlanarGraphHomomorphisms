module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBPass

/-!
# The relistings and the wrapped pass of the clearing send the old occurrences back (Lemma 14.39 (b))

A face listed from another dart (`Record.relistPlain`, `Record.relistKeep`), the rotated content with its form set
aside (`Record.wrapFix`, `Record.relistFix`) and the wrapped pass (`Record.wrapPassRec`) write their programs after
the one before, send every occurrence of an old node back to an occurrence of the same letter, and keep the shared
old leaves shared (`Record.OccsKept`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **Appending nodes to the program keeps the occurrences of the old nodes.** -/
theorem Record.ExtOK.occsKept {r r' : Record} (E : Record.ExtOK Cat K r r') : Record.OccsKept Cat K r r' :=
  ⟨E.prefix, fun _ hN => E.oldOccBack hN⟩

/-- **A rotated content keeps the occurrences of the old nodes.** -/
theorem Record.RotContent.occBack {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}
    (h : Record.RotContent Cat K s V fi Y C) {N : ℕ} (hN : N ≤ s.program.length) : Record.OccBack Cat K N s V :=
  fun q hq _ p x hx => by
    obtain ⟨y, hy, -⟩ := h.leafOcc q (by omega) p x hx
    exact ⟨y, hy⟩

section Relist

variable {r : Record} {fi j : ℕ}

/-- **A face listed from another dart keeps the occurrences of the old nodes.** -/
theorem relistPlain_occsKept (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (hS : StageInv K letters r) (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.relistPlain fi j) := by
  have hSV := relistPlain_stageInv hS hK hfi hj
  set G : Record := r.pushExpr (r.relistNode fi j) with hG
  set V := r.relistPlain fi j with hV
  have hc := relist_content_lt hS hfi
  have hmem := faceGet_mem hfi
  -- the record with the rotated content appended
  have hlt : ∀ f, Record.faceContent r f < r.exprs.length := by
    intro f
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf)
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact lt_of_exprLegs_some hl
    · show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]; show 0 < _; omega
  have hSD : Record.SameDiagram Cat K r G := Record.sameDiagram_grow htr hCat hK hS.backward hS.typed hS.exprsBelow
    hS.exprBackward hP.1.covered rfl rfl rfl rfl rfl hlt
  have hEG : r.Extends G := ⟨⟨[], by simp [hG, Record.pushExpr]⟩, ⟨_, rfl⟩⟩
  have hlegsG : ∀ f, G.exprLegs K (Record.faceContent G f) = r.exprLegs K (Record.faceContent r f) := fun f =>
    exprLegs_extend (K := K) hK hEG hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ (hlt f)
  have hRG := hSD.plusRunInvW hP.1.runs
  have hFG := hSD.face_cover hlegsG hP.2
  have hcovV : Record.Covered Cat K V := by
    intro e he
    rw [relistPlain_exprs, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hP.1.covered e he
    · trivial
  have hcovG : Record.Covered Cat K G := hcovV
  have hTG : G.WellTyped K := hSV.typed
  -- the rotation
  obtain ⟨TA, TB, hl, hlen, hne, hon, hwA, hwB, -⟩ := relistPlain_split hS hfi hj
  have hfcG : Record.faceContent G fi = (r.faceGet fi).2.2 := rfl
  have hread : Record.faceReading (G.faces.getD fi ([], [], 0)) = r.relistFront fi j ++ r.relistBack fi j :=
    relist_reading hj
  have hperm : ((r.relistFace fi j r.exprs.length).2.1.flatten).Perm ((G.faces.getD fi ([], [], 0)).2.1.flatten) := by
    refine ((faceReading_perm _).symm.trans ?_).trans (faceReading_perm _)
    rw [relist_reading' hj, hread]; exact List.perm_append_comm
  have hnd : ((r.relistFront fi j ++ r.relistBack fi j).map RItem.vacPair).Nodup := by
    rw [← hread]; exact vac_pairs_face hS.keyed hmem
  have hw : itemsWord G.program (TA ++ TB) = (r.relistFront fi j ++ r.relistBack fi j).flatMap G.itemWord := by
    rw [show itemsWord G.program (TA ++ TB) = itemsWord r.program TA ++ itemsWord r.program TB by
      simp [itemsWord]; rfl, List.flatMap_append, hwA, hwB]; rfl
  obtain ⟨T₁, T₂, hsp, hlc', -, -, hrc⟩ := Record.rotContent_step (Cat := Cat) (s := G) (V := V) (fi := fi)
    (fV := r.relistFace fi j r.exprs.length) (A₁ := r.relistFront fi j) (A₂ := r.relistBack fi j)
    (c' := r.exprs.length) (n := r.relistLetters fi j) (ta := TA ++ TB)
    hWL hOW hTG hcovG rfl rfl rfl rfl rfl hfi rfl hread (relist_reading' hj _) hperm
    (by show (r.exprs ++ [r.relistNode fi j])[r.exprs.length]? = _; simp [Record.relistNode]; rfl) hc
    (by rw [hlegsG]; exact hl) rfl hw hnd (hFG fi (show fi < G.faces.length from hfi))
  refine Record.OccsKept.of_occBack ⟨[], by simp [hV]⟩ ?_ fun q _ h => (relistPlain_shared hfi hj q).mpr h
  exact (hSD.occBack _).trans (hrc.occBack (le_refl _)) hRG (le_refl _)

/-- **A face listed from another dart, its items read first empty, keeps the occurrences of the old nodes.** -/
theorem relistKeep_occsKept (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hA : r.relistFront fi j = []) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.relistKeep fi j) := by
  have hS := relistKeep_sameDiagram (Cat := Cat) (K := K) hfi hj hA
  have hS := relistKeep_sameDiagram (Cat := Cat) (K := K) hfi hj hA
  refine Record.OccsKept.of_occBack (by rw [hS.program]) (hS.occBack _)
    fun q _ h => ⟨h.1, fun p hp => h.2 p ((itemNodes_relistKeep hfi p).mp hp)⟩

end Relist

/-- **The rotated content with its form set aside keeps the occurrences of the old nodes.** -/
theorem wrapFix_occsKept
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {s : Record} {fm : BVForm} {n kk p : ℕ} {T₁ T₂ : List Item}
    (hS : StageInv K letters s) (hSS : StageInv K letters (s.wrapFix ops fm n p))
    (hG : WrapGhost K Kt s fm n kk T₁ T₂) (hp : p < s.program.length)
    (hw : s.program.word p = WordNode.dualWord (itemsWord s.program T₁))
    (hnf : ∃ f < s.faces.length, Record.faceContent s f = n)
    (hpR : ∀ q c o, s.program.getD q .empty = .letter c o → ProgReach s.program p q →
      ∃ x ∈ Record.itemNodes s, ProgReach s.program x q)
    (hrs : (s.wrapFix ops fm n p).RotSides)
    (hX : Record.FormAtX Cat K (s.wrapFix ops fm n p) fm.map fm.node)
    (hcodes : (codesAt (Record.nodeTagged Cat K (s.wrapFix ops fm n p) fm.map) 0).Nodup)
    (hT : Record.TgtNodesAt K (s.wrapFix ops fm n p) fm.node)
    (hP : PlusInv Cat K s ∧ FaceCover Cat K s) :
    Record.OccsKept Cat K s (s.wrapFix ops fm n p) := by
  set S := s.wrapFix ops fm n p with hSdef
  set N := s.exprs.length with hN
  set eR := rotSideNode ops true (s.program.word p) p fm.right with heR
  set eL := rotSideNode ops false (s.program.word p) p fm.left with heL
  set eM : ENode := .rotMap N (N + 1) fm.map (s.program.word p).length with heM
  set eS : ENode := .scalar (ops.rotConst fm.right fm.left (s.program.word p)) (N + 2) with heS
  have hwn : wrapNodes ops s fm p = [eR, eL, eM, eS] := rfl
  have hSe : S.exprs = s.exprs ++ [eR, eL, eM, eS] := by rw [← hwn]; rfl
  -- the diagram
  have hlt : ∀ f, Record.faceContent s f < N := by
    intro f
    by_cases hf : f < s.faces.length
    · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf)
      show (s.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact lt_of_exprLegs_some hl
    · obtain ⟨f₀, hf₀, -⟩ := hnf
      obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf₀)
      show (s.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]; show 0 < _
      have := lt_of_exprLegs_some hl; omega
  have hSD : Record.SameDiagram Cat K s S := Record.sameDiagram_grow htr hCat hK hS.backward hS.typed hS.exprsBelow
    hS.exprBackward hP.1.covered rfl hSe rfl rfl rfl hlt
  have hEx : s.Extends S := ⟨⟨[], by simp [hSdef, Record.wrapFix]⟩, ⟨_, hSe⟩⟩
  obtain ⟨⟨more, hmore⟩, -⟩ := hEx
  exact Record.OccsKept.of_occBack ⟨more, hmore.symm⟩ (hSD.occBack _) fun q _ h => (wrapFix_shared ops hpR q).mpr h

section Fix

variable {r : Record} {fi j : ℕ}

/-- **A face listed from another dart with the form of its rotated content keeps the occurrences of the old nodes.** -/
theorem relistFix_occsKept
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
    Record.OccsKept Cat K r (r.relistFix ops fi j) := by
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
  exact (relistPlain_occsKept htr hCat hNew hK (hWL _) (hOW _) hS hfi hj hP).trans (E.occsKept.trans
    (wrapFix_occsKept ops htr hCat hNew hK hWL hOW hrc hSp hnil happ hS₃ hSS hG₃ hp hw hnf hpR hrsR hX hcodes hT hP₃))

end Fix

end SymPlGH.Paper.Section14Record
