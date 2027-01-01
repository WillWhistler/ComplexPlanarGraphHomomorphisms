module

public import SymPlGH.Paper.Section14RecordMoveWBClearFrontDual
public import SymPlGH.Paper.Section14RecordMoveWLP

/-!
# The pass of a deleted corner at a face listed with `b` first and `a` last (proof of Theorem 14.10, `Clearing`)

When the face of the darts `a = R (L k)` and `b = L (L k)` is listed as `b, …, a`, the pass needs it listed from `a`.
The wrapped pass (`Record.wrapPassRec`) lists the face from `a` (`Record.relistPlain`, the content rotated by the
items of `a`, its form set aside), makes the pass (`Record.passRec`), writes the node for the dual of the string of
the items of `a` (the moved stretch, whose string the pass wrote, and the items after it, `frontDual`), and gives the
rotated content its form across that node (`Record.wrapFix`). It keeps the invariants between the stages and the sound
forms (`wrapPassRec_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem itemsString_dual_wb (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), itemsString ws (wlpDualPairs l) = WordNode.dualWord (itemsString ws l)
  | [] => rfl
  | x :: l => by
    have ih := itemsString_dual_wb ws l
    unfold wlpDualPairs at ih ⊢
    rw [List.reverse_cons, List.map_append, itemsString, List.flatMap_append, ← itemsString, ih]
    simp only [itemsString, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    rw [crossWord_not', dualWord_append']

theorem itemsString_wlpItemPair_wb (r : Record) (l : List RItem) :
    itemsString r.program (l.map r.wlpItemPair) = l.flatMap r.itemWord := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [List.map_cons, itemsString, List.flatMap_cons] at ih ⊢
    rw [ih]
    congr 1
    unfold Record.wlpItemPair Record.itemWord crossWord
    rcases it with ⟨key, side, node⟩
    rcases side with _ | _ | _
    · rfl
    · cases ((r.rtrees.map (RTree.invOf key)).reduceOption.headD false) <;>
        simp [WordNode.dualWord, List.map_reverse, Function.comp_def]
    · rfl

theorem piecesWord_eq_itemsString (ws : WordProgram) (ps : List (ℕ × Bool)) : piecesWord ws ps = itemsString ws ps :=
  rfl

theorem itemsString_append_prog_wb (ws more : WordProgram) (l : List (ℕ × Bool)) (h : ∀ x ∈ l, x.1 < ws.length) :
    itemsString (ws ++ more) l = itemsString ws l := by
  unfold itemsString
  exact List.flatMap_congr fun x hx => by simp only [crossWord, WordProgram.word_append _ _ (h x hx)]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The moved items read the strings of the pieces**, before the pass. -/
theorem passMoved_itemWord (hS : StageInv K letters r) :
    (r.passMoved k).map r.itemWord = (intervalPieces (r.passFz k)).map (pieceWord r.program) := by
  unfold Record.passMoved intervalItems intervalPieces
  rw [List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  have htr : t.2 ∈ r.trees := by
    cases hl : r.stretches.lookup (r.graph.L k) with
    | none => simp [Record.passFz, Record.stretchOf, hl] at ht
    | some l =>
      simp only [Record.passFz, Record.stretchOf, hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(r.graph.L k, l), by rw [e]; simp, ?_⟩)
      exact List.mem_map_of_mem ht
  have hnd : t.2.keys.Nodup := (List.nodup_flatMap.mp hS.keysNodup).1 _ htr
  have := RTree.ritems_words r.program r.invAt t.2 hnd fun key b hb => invAt_of hS htr hb
  rw [← this]
  exact List.map_congr_left fun it _ => itemWord_eq _ it

namespace Record

variable (r : Record) (k fi : ℕ)

/-- The dart from which the face `fi` is listed for the pass: its last one. -/
def wrapJ : ℕ := (r.faceGet fi).1.length - 1

/-- The record after the change of listing and the pass. -/
def wrapMid : Record := (r.relistPlain fi (r.wrapJ fi)).passRec k

/-- The dual pieces of the items of `a` after the moved stretch. -/
def wrapXs : List (ℕ × Bool) :=
  wlpDualPairs (((r.relistFront fi (r.wrapJ fi)).drop (r.passMoved k).length).map r.wlpItemPair)

/-- The program with the node for the dual of the string of the items of `a`, and the node. -/
def wrapFd : WordProgram × ℕ := frontDual (r.wrapMid k fi).program (r.passWy k).2 (r.wrapXs k fi)

/-- The form of the content of the face `fi`, set aside by the change of listing. -/
def wrapOldForm : BVForm := (r.formOfNode (r.faceGet fi).2.2).getD ⟨0, none, none, 0⟩

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The wrapped pass of the deleted corner at `k`**, at the face `fi` listed `b, …, a`. -/
def wrapPassRec (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    Record :=
  ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)).wrapFix ops
    (r.wrapOldForm fi) r.exprs.length (r.wrapFd k fi).2

end Record

section Spec

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The listing of the face from its last dart, and the items read first: those of `a`. -/
theorem wrap_front {fi : ℕ} (hS : StageInv K letters r) (hfi : fi < r.faces.length) {mid : List ℕ}
    (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k]) (n : ℕ) :
    (r.relistFace fi (r.wrapJ fi) n).1 = r.passA k :: r.passB k :: mid ∧
      r.relistFront fi (r.wrapJ fi) = faceItems (r.relistFace fi (r.wrapJ fi) n) (r.passA k) ∧
      r.wrapJ fi ≤ (r.faceGet fi).2.1.length := by
  have hlen : (r.faceGet fi).2.1.length = (r.faceGet fi).1.length := hS.facesNodup.2.2 _ (faceGet_mem hfi)
  have hL : (r.faceGet fi).1.length = mid.length + 2 := by rw [hwrap]; simp
  have hj : r.wrapJ fi = mid.length + 1 := by unfold Record.wrapJ; omega
  have h1 : (r.relistFace fi (r.wrapJ fi) n).1 = r.passA k :: r.passB k :: mid := by
    simp only [Record.relistFace]
    rw [hwrap, hj, show r.passB k :: mid ++ [r.passA k] = (r.passB k :: mid) ++ [r.passA k] from rfl,
      show mid.length + 1 = (r.passB k :: mid).length by simp, List.rotate_append_length_eq]
    rfl
  refine ⟨h1, ?_, by omega⟩
  set E := (r.faceGet fi).2.1 with hE
  have hEl : E.length = mid.length + 2 := by rw [hlen, hL]
  have hdrop : E.drop (r.wrapJ fi) = [E[mid.length + 1]'(by omega)] := by
    rw [hj, List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  unfold Record.relistFront faceItems
  rw [h1, ← hE, hdrop]
  simp only [List.reverse_singleton, List.flatten_cons, List.flatten_nil, List.append_nil, List.idxOf_cons_self]
  simp only [Record.relistFace]
  rw [← hE, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_rotate]
  congr 1
  rw [hj, hEl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- **The wrapped pass keeps the invariants between the stages and the sound forms** (also after the nodes for the
dual string are written), when the pass at the relisted
record is at a place as `PassSpot` says and the face of `k` is not the relisted face. -/
theorem wrapPassRec_spec (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) {fi : ℕ}
    (hfi : fi < r.faces.length) {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k)
    (hc : ((r.relistPlain fi (r.wrapJ fi)).passCupFace k).2.2 ≠ r.exprs.length) :
    StageInv K letters ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)) ∧
      StageInv K letters (r.wrapPassRec k fi ops) ∧ (r.wrapPassRec k fi ops).FormsSound K Kt := by
  obtain ⟨hf1, hfront, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hF₁ := relistPlain_formsSoundOff (j := r.wrapJ fi) hS hK hfi hF
  -- the form set aside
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
  -- the pass
  obtain ⟨hS₂, hF₂⟩ := passRec_stageInv_off hS₁ hF₁ hs₁ hc hK hdim PL M
  have hG₂ := passRec_ghost hS₁ hs₁ hF₁ hc hK hG₁
  -- the node of the moved stretch
  obtain ⟨⟨m₁, hm₁⟩, hBy, hY, hYw, -⟩ := passWy_facts hS₁ hs₁
  obtain ⟨⟨m₂, hm₂, -, -⟩, -⟩ := passCrossing_facts (K' := (r.relistPlain fi (r.wrapJ fi)).keyBound) (found := (r.relistPlain fi (r.wrapJ fi)).passFound k)
    hBy hY (fun κ p inv h => by
      obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS₁ h
      rw [hm₁, List.length_append]; omega)
  have hws : ((r.relistPlain fi (r.wrapJ fi)).passRec k).program = ((r.relistPlain fi (r.wrapJ fi)).passWy k).1 ++ m₂ := by
    rw [passRec_program hs₁.fz_ne]
    show ((r.relistPlain fi (r.wrapJ fi)).passPc k).1 = _
    rw [Record.passPc, hm₂]
  have hwy : (r.relistPlain fi (r.wrapJ fi)).passWy k = r.passWy k := rfl
  have hw_lt : (r.passWy k).2 < ((r.relistPlain fi (r.wrapJ fi)).passRec k).program.length := by
    rw [hws, List.length_append, ← hwy]; omega
  have hw_word : ((r.relistPlain fi (r.wrapJ fi)).passRec k).program.word (r.passWy k).2 = piecesWord r.program (intervalPieces (r.passFz k)) := by
    rw [hws, ← hwy, WordProgram.word_append _ _ hY, hYw]; rfl
  have hp₂ : ∃ more, ((r.relistPlain fi (r.wrapJ fi)).passRec k).program = r.program ++ more := ⟨m₁ ++ m₂, by rw [hws, hm₁, List.append_assoc]; rfl⟩
  obtain ⟨m₃, hm₃⟩ := hp₂
  -- the items of `a`
  have hmem₁ : r.relistFace fi (r.wrapJ fi) r.exprs.length ∈ (r.relistPlain fi (r.wrapJ fi)).faces := by
    rw [relistPlain_faces]
    exact List.mem_iff_getElem.mpr ⟨fi, by simpa using hfi, by simp⟩
  have hpre := stretch_prefix hS₁ hmem₁ (show (r.relistPlain fi (r.wrapJ fi)).passA k ∈ (r.relistFace fi (r.wrapJ fi) r.exprs.length).1 by
    rw [hf1]; exact List.mem_cons_self)
  rw [passR_a hs₁, stretchItems_lk] at hpre
  change r.passMoved k <+: faceItems (r.relistFace fi (r.wrapJ fi) r.exprs.length) (r.passA k) at hpre
  rw [← hfront] at hpre
  set X := (r.relistFront fi (r.wrapJ fi)).drop (r.passMoved k).length with hX
  have hsplit : r.relistFront fi (r.wrapJ fi) = r.passMoved k ++ X := by
    obtain ⟨t, ht⟩ := hpre
    rw [hX, ← ht]
    have : ((r.relistPlain fi (r.wrapJ fi)).passMoved k).length = (r.passMoved k).length := rfl
    simp
  have hXmem : ∀ it ∈ X, it ∈ r.allItems := by
    intro it hit
    have hit' : it ∈ r.relistFront fi (r.wrapJ fi) := by rw [hsplit]; exact List.mem_append_right _ hit
    unfold Record.relistFront at hit'
    have := List.mem_flatten.mp hit'
    obtain ⟨l, hl, hitl⟩ := this
    refine List.mem_flatMap.mpr ⟨r.faceGet fi, faceGet_mem hfi, List.mem_flatten.mpr ⟨l, ?_, hitl⟩⟩
    exact List.mem_of_mem_drop (List.mem_reverse.mp hl)
  have hxs : ∀ x ∈ r.wrapXs k fi, x.1 < ((r.relistPlain fi (r.wrapJ fi)).passRec k).program.length := by
    intro x hx
    simp only [Record.wrapXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
    have := stage_item_node_lt hS it (hXmem it (by rw [hX]; exact hit))
    rw [hm₃, List.length_append]
    simp only [Record.wlpItemPair]; omega
  -- the node for the dual of the string of the items of `a`
  obtain ⟨⟨m₄, hm₄⟩, hB₄, hp₄, hpw₄, hne₄, hon₄, -⟩ :=
    frontDual_spec hS₂.backward hw_lt hS₂.wordsNonempty hS₂.programOn (r.wrapXs k fi) hxs
  have hfd : r.wrapFd k fi = frontDual ((r.relistPlain fi (r.wrapJ fi)).passRec k).program (r.passWy k).2 (r.wrapXs k fi) := rfl
  set more := (r.wrapFd k fi).1.drop ((r.relistPlain fi (r.wrapJ fi)).passRec k).program.length with hmore
  have hprog : ((r.relistPlain fi (r.wrapJ fi)).passRec k).program ++ more = (r.wrapFd k fi).1 := by
    rw [hmore, hfd, hm₄, List.drop_left]
  set s := ((r.relistPlain fi (r.wrapJ fi)).passRec k).pushWords more with hs
  have hsp : s.program = (r.wrapFd k fi).1 := hprog
  have hS₃ : StageInv K letters s :=
    pushWords_stageInv hS₂ hK (by rw [hprog, hfd]; exact hB₄) (by rw [hprog, hfd]; exact hne₄)
      (by rw [hprog, hfd]; exact hon₄)
  have hF₃ := pushWords_formsSoundOff (more := more) hS₂ hK hF₂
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
  exact ⟨hS₃, wrapFix_spec ops hrot hdim PL M hbank hS₃ hK hF₃ hG₃ hp hw⟩

/-- **The counts of the wrapped pass**: the dart code, exponent, leaves, corner and readout leaves and roots of the
vertex trees are kept; the program with three for each crossing grows by those of the pass and at most two for each
dual piece and two; the expressions by those of the pass and five. -/
theorem wrapPassRec_counts (hS : StageInv K letters r) (hK : K.DetachedLocal) {fi : ℕ} (hfi : fi < r.faces.length)
    {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k) :
    (r.wrapPassRec k fi ops).graph = r.graph ∧ (r.wrapPassRec k fi ops).q = r.q ∧
      (r.wrapPassRec k fi ops).treeLeaves = r.treeLeaves ∧
      (r.wrapPassRec k fi ops).treeCorners = r.treeCorners ∧
      (r.wrapPassRec k fi ops).treeReadouts = r.treeReadouts ∧
      (r.wrapPassRec k fi ops).vertexTrees.map Prod.fst = r.vertexTrees.map Prod.fst ∧
      (r.wrapPassRec k fi ops).programNodes + 3 * (r.wrapPassRec k fi ops).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + (3 * ((r.passFz k).map fun f => f.2.nodes).sum + 2) +
          (2 * (r.wrapXs k fi).length + 2) ∧
      (r.wrapPassRec k fi ops).exprNodes = r.exprNodes + 2 * (intervalPieces (r.passFz k)).length + 5 := by
  obtain ⟨-, -, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := passRec_counts_spec hS₁ (fun _ => hs₁)
  have hl := frontDual_length_le (r.wrapMid k fi).program (r.passWy k).2 (r.wrapXs k fi)
  have hpush : ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)).program.length
      ≤ (r.wrapMid k fi).program.length + 2 * (r.wrapXs k fi).length + 2 := by
    simp only [Record.pushWords, List.length_append, List.length_drop]
    have : (r.wrapFd k fi).1.length ≤ (r.wrapMid k fi).program.length + 2 * (r.wrapXs k fi).length + 2 := hl
    omega
  have hexW : (r.wrapPassRec k fi ops).exprs.length = (r.wrapMid k fi).exprs.length + 4 := by
    simp [Record.wrapPassRec, Record.wrapFix, Record.pushWords, wrapNodes, rotateNodes]
  have hpW : (r.wrapPassRec k fi ops).program =
      ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)).program := rfl
  have hm₁ : (r.wrapMid k fi).exprNodes = (r.relistPlain fi (r.wrapJ fi)).exprNodes +
      2 * (intervalPieces (r.passFz k)).length := h8
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · have hc : (r.wrapPassRec k fi ops).treeCrossings =
        ((r.relistPlain fi (r.wrapJ fi)).passRec k).treeCrossings := rfl
    have hc₁ : (r.relistPlain fi (r.wrapJ fi)).treeCrossings = r.treeCrossings := rfl
    have hp₁ : (r.relistPlain fi (r.wrapJ fi)).programNodes = r.programNodes := rfl
    have hfz : (r.relistPlain fi (r.wrapJ fi)).passFz k = r.passFz k := rfl
    have hpw : (r.wrapPassRec k fi ops).program.length ≤
        ((r.relistPlain fi (r.wrapJ fi)).passRec k).program.length + 2 * (r.wrapXs k fi).length + 2 := by
      rw [hpW]; exact hpush
    rw [hc₁, hp₁, hfz] at h7
    unfold Record.programNodes at h7 ⊢
    rw [hc]
    omega
  · unfold Record.exprNodes at hm₁ ⊢
    rw [hexW, hm₁, relistPlain_length]
    omega
end Spec

end SymPlGH.Paper.Section14Record
