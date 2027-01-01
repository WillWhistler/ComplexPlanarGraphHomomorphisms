module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupReadings
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxCupR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPorts
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes
public import SymPlGH.Paper.Section14RecordMoveWLPInvWords
public import SymPlGH.Paper.Section14RecordMoveShadedFormsLengths
public import SymPlGH.Paper.Section14RecordEntranceRunInv

/-!
# The runs of the shaded doubled leaf: the cups of `W` absorbed into the box (Lemma
14.39(d))

From the closed tree of the leaf put into the box (`Record.slTreeBoxed`) the cups of `W` are absorbed in two steps of
taking away a chain of cups and a block of crossings (`Record.UncupHyps`), the outermost chain first:

* the chain of the cups of the trees of the left side, written last (`Record.slLeftUncupped` after it); for the leaf
  at `x` the block is the near sides of the items `ℓ` of the trees of the left side and the far sides of their
  crossings move to the box, for the leaf at `y` the block is the near sides of those far sides and the items `ℓ`
  move to the box;
* the chain of the cups of the string of `I` (`Record.slUncupped` after it); for the leaf at `x` the block is the near
  side of the far side of `2b` and the near sides of `I` move to the box, for the leaf at `y` the block is the near
  sides of the near sides of `I` and the far side of `2b` moves to the box.

The letters of the target items of the contents match the letters of the readings block by block, since the target
items of the content of `W` before the box read the strings of the reading of `W`, the contents are cut where the
cups are placed, and the strings of the crossings `2b` and of the trees of the left side have as many letters as the
items they replace (`Record.slUncups_links`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Letters -/

theorem wordLen_map_relabel (r : Record) (B : ℕ) (N : List ℕ) (l : List RItem) :
    ((l.map (relabel B N)).flatMap r.itemWord).length = sbItemsLen r.program l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, length_itemWord, sbItemsLen,
      List.sum_cons, relabel_node]

/-- **Target items reading the strings of reading items have as many letters as their slots.** -/
theorem pLen_eq_slots {S Pb : Record} (hp : S.program = Pb.program) {l : List Item}
    (hl : ∀ it ∈ l, it.InProgram Pb.program) {l' : List RItem} (hw : itemsWord Pb.program l = l'.flatMap Pb.itemWord) :
    Cat.pLen Pb.program (Cat.ports Pb.program l) = (Record.itemSlots Cat S l').length := by
  rw [pLen_ports_flat _ _ hl]
  unfold flatLenItems
  rw [hw, length_flatW_flatMap_itemWord, itemSlots_prog hp]
  rfl

theorem slots_of_nodes (S : Record) {l l' : List RItem} (h : l.map RItem.node = l'.map RItem.node) :
    (Record.itemSlots Cat S l).length = (Record.itemSlots Cat S l').length := by
  rw [length_itemSlots, length_itemSlots]
  have e : l.map (fun it => Record.itemLen Cat S it.node) = l'.map (fun it => Record.itemLen Cat S it.node) := by
    have := congrArg (List.map (Record.itemLen Cat S)) h
    simpa [List.map_map, Function.comp_def] using this
  rw [e]

theorem inProgram_pieces {ws : WordProgram} {pn : List ℕ} (h : ∀ p ∈ pn, p < ws.length) :
    (∀ it ∈ fwdItems pn, it.InProgram ws) ∧ ∀ it ∈ dualRevItems pn, it.InProgram ws := by
  refine ⟨fun it hit => ?_, fun it hit => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit; exact h p hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit; exact h p (List.mem_reverse.mp hp)

theorem pLen_dualRev {ws : WordProgram} {pn : List ℕ} (h : ∀ p ∈ pn, p < ws.length) :
    Cat.pLen ws (Cat.ports ws (dualRevItems pn)) = Cat.pLen ws (Cat.ports ws (fwdItems pn)) := by
  rw [pLen_ports_flat _ _ (inProgram_pieces h).2, pLen_ports_flat _ _ (inProgram_pieces h).1]
  unfold flatLenItems
  rw [itemsWord_dualRevItems_fwd, length_flatW_dualWord]

theorem len_dualRev (ws : WordProgram) (pn : List ℕ) :
    (itemsWord ws (dualRevItems pn)).length = (itemsWord ws (fwdItems pn)).length := by
  rw [itemsWord_dualRevItems_fwd, dualWord_length]

/-- The item of a block of the items of a tree. -/
theorem tItem_block {t : RTree} {A B C : List RItem} (ht : t.ritems = A ++ B ++ C) {i : ℕ} (hi : i < B.length) :
    tItem t (A.length + i) = B[i] := by
  unfold tItem
  rw [List.getD_eq_getElem _ _ (by rw [ht]; simp; omega)]
  simp only [ht, List.append_assoc]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
  simp

/-- **The far sides of the crossings of a stretch have the nodes of their near sides.** -/
theorem sbStretchFar_node : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    ∀ it ∈ sbStretchFar fs ks ns, ∃ it' ∈ sbStretchNear fs ks ns, it'.node = it.node
  | [], _, _, it, h => by simp [sbStretchFar] at h
  | f :: fs, ks, ns, it, h => by
    unfold sbStretchFar at h
    unfold sbStretchNear
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte] at h ⊢
      obtain ⟨it', h1, h2⟩ := sbStretchFar_node fs ks ns it h
      exact ⟨it', List.mem_append_right _ h1, h2⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hn : ns.headD none with
      | none =>
        simp only [hn] at h ⊢
        exact sbStretchFar_node fs ks.tail ns.tail it h
      | some p =>
        simp only [hn] at h ⊢
        rcases List.mem_append.mp h with h | h
        · obtain ⟨it', h1, h2⟩ := sbStretchFar_node fs ks.tail ns.tail it h
          exact ⟨it', List.mem_cons_of_mem _ h1, h2⟩
        · rw [List.mem_singleton] at h; subst h
          exact ⟨_, List.mem_cons_self, rfl⟩

namespace Record

section Boxed

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

theorem itemNodes_stage_W {S : Record} {iW : ℕ} {fst : List ℕ} {VT : List (ℕ × RTree)} {r₀ : Record} {t : RTree}
    {kf : ℕ → ℕ} {js : List ℕ} {rdW : List RItem} {cW : ℕ} {rdB : List RItem} {cB : ℕ} (hW : iW < S.faces.length)
    {it : RItem} (h : it ∈ rdW) : it.node ∈ Record.itemNodes (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB) := by
  unfold Record.itemNodes
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allItems_of_faceReading (g := iW) ?_)))
  rw [boxStage_getD_W _ _ _ _ _ _ _ _ _ _ _ _ hW, faceReading_single]; exact h

theorem itemNodes_stage_B {S : Record} {iW : ℕ} {fst : List ℕ} {VT : List (ℕ × RTree)} {r₀ : Record} {t : RTree}
    {kf : ℕ → ℕ} {js : List ℕ} {rdW : List RItem} {cW : ℕ} {rdB : List RItem} {cB : ℕ}
    {it : RItem} (h : it ∈ rdB) : it.node ∈ Record.itemNodes (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB) := by
  unfold Record.itemNodes
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
    (mem_allItems_of_faceReading (g := S.faces.length) ?_)))
  rw [boxStage_getD_B, faceReading_single]; exact h

theorem slNK_nodes {A B C : List RItem} (ht : (r.slTu₀ d).ritems = A ++ B ++ C) :
    (r.slNK ops R d A.length B.length).map RItem.node = B.map RItem.node := by
  refine List.ext_getElem (by simp [slNK]) fun i h1 h2 => ?_
  simp only [slNK, List.length_map, List.length_range] at h1
  simp only [slNK, List.getElem_map, List.getElem_range]
  rw [tItem_block ht h1]

/-- **The targets of the faces of the record with the closed tree in the box are as long as their readings.** -/
theorem slTreeBoxed_tgtLen (hWF : Record.WrapFacts Cat K (r.slPreBox ops R d))
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program)
    (hback : Backward R.program) (hslot : SlotOK (r.slTreeRec ops R d) (r.slTu₀ d))
    (htgt : (runTgt (Cat.plusProgram R.program)
      (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat R.program (r.slTu₀ d)) :
    ∀ f < (r.slTreeRec ops R d).faces.length + 1,
      (runTgt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slTreeBoxed ops scale R d N) f) 0).length =
      (Record.readingSlots Cat (r.slTreeBoxed ops scale R d N) f).length := by
  set S := r.slTreeRec ops R d with hS
  set P0 := r.slPreBox ops R d with hP0
  have htag : Record.nodeTagged Cat K (r.slTreeBoxed ops scale R d N) = Record.nodeTagged Cat K P0 :=
    nodeTagged_congr rfl rfl
  intro f hf
  have hSf : S.faces = P0.faces := rfl
  unfold Record.tagF
  rw [htag]
  by_cases hlt : f < S.faces.length
  · have hg := treeBoxed_getD_old (r := S) (i := r.slTuIdx d) (t := r.slTu₀ d) (kf := r.slBoxKf ops R d)
      (c := (r.slCoarse ops scale d N).2.node) hlt
    have hc : Record.faceContent (r.slTreeBoxed ops scale R d N) f = Record.faceContent P0 f := by
      unfold Record.faceContent; rw [show r.slTreeBoxed ops scale R d N = S.treeBoxed _ _ _ _ from rfl, hg]; rfl
    rw [hc]
    have hf' : f < P0.faces.length := by rw [← hSf]; exact hlt
    obtain ⟨tt, htt, hw⟩ := hWF.words f hf'
    have e1 := length_runTgt_of_words (Cat := Cat) (K := K) (r := P0) hl hold hWF.typed hWF.covered htt hw
    unfold Record.tagF at e1
    rw [show (Cat.plusProgram R.program) = Cat.plusProgram P0.program from rfl, e1]
    rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots,
      show r.slTreeBoxed ops scale R d N = S.treeBoxed _ _ _ _ from rfl, hg, faceReading_boxNear]
    rw [itemSlots_prog (r := P0) (r' := S.treeBoxed (r.slTuIdx d) (r.slTu₀ d) (r.slBoxKf ops R d)
      (r.slCoarse ops scale d N).2.node) rfl]
    refine (slots_of_nodes P0 ?_).symm
    rw [List.map_map]
    refine List.map_congr_left fun it _ => ?_
    simp only [Function.comp_apply, boxNear]
    split <;> rfl
  · have hfB : f = S.faces.length := by omega
    subst hfB
    have hg := treeBoxed_getD_box (r := S) (i := r.slTuIdx d) (t := r.slTu₀ d) (kf := r.slBoxKf ops R d)
      (c := (r.slCoarse ops scale d N).2.node)
    unfold Record.faceContent
    rw [readingSlots_eq_itemSlots, show r.slTreeBoxed ops scale R d N = S.treeBoxed _ _ _ _ from rfl, hg,
      faceReading_single]
    simp only
    rw [htgt]
    show mapTreeLen Cat S.program _ = _
    rw [← (mapTreePart_slots (Cat := Cat) (r := S) hback _ hslot).1, treeSlots_eq_range, length_itemSlots,
      List.length_flatMap]
    simp [List.map_reverse, List.sum_reverse, Function.comp_def]
    rfl

/-- **The contents of `W` along the cups**: the content of the rotated `W` cut where the cup of `I` goes, the
content with that cup cut where the cups of the trees of the left side go, and the content with all cups. -/
theorem slCupContents (hWF : Record.WrapFacts Cat K (r.slPreBox ops R d))
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program)
    (hWN : ∀ p < R.program.length, R.program.word p ≠ [])
    (hc0 : (r.slRf₂ ops d).2.node < R.exprs.length)
    (hpn : ∀ y ∈ r.sbIPieces d ++ r.sbLeftPieces d, y < R.program.length)
    {A B : List Item} (hcut : (r.slPreBox ops R d).exprLegs K (r.slRf₂ ops d).2.node = some ([], A ++ B))
    (hposI : r.slPosI R d = (itemsWord R.program A).length)
    {C D : List Item} (hCD : A ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ B = C ++ D)
    (hposL : r.slPosL R d = (itemsWord R.program C).length) :
    (r.slPreBox ops R d).exprLegs K (r.slCI ops R d) = some ([], C ++ D) ∧
    (r.slPreBox ops R d).exprLegs K (r.slCupExprs ops R d).2 =
      some ([], C ++ fwdItems (r.sbLeftPieces d) ++ dualRevItems (r.sbLeftPieces d) ++ D) ∧
    Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCI ops R d) = Cat.chainE R.program
      (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slRf₂ ops d).2.node)
      (Cat.cupDatas R.program (A, B) (r.sbIPieces d) (r.sbIPieces d).length) ∧
    Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCupExprs ops R d).2 = Cat.chainE R.program
      (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCI ops R d))
      (Cat.cupDatas R.program (C, D) (r.sbLeftPieces d) (r.sbLeftPieces d).length) := by
  set P0 := r.slPreBox ops R d with hP0
  set c0 := (r.slRf₂ ops d).2.node with hc0d
  set Ip := r.sbIPieces d with hIp
  set Lp := r.sbLeftPieces d with hLp
  set nestI := slNestCups R.program Ip R.exprs.length c0 (r.slPosI R d) with hnestI
  set cI := r.slCI ops R d with hcI
  have hcI' : cI = if Ip = [] then c0 else R.exprs.length + Ip.length - 1 := rfl
  set nestL := slNestCups R.program Lp (R.exprs ++ nestI).length cI (r.slPosL R d) with hnestL
  have hex : P0.exprs = R.exprs ++ nestI ++ nestL := rfl
  have hc_l : (r.slCupExprs ops R d).2 = if Lp = [] then cI else (R.exprs ++ nestI).length + Lp.length - 1 := rfl
  have hT := hWF.typed
  have hpI : ∀ y ∈ Ip, y < R.program.length := fun y hy => hpn y (List.mem_append_left _ hy)
  have hpL : ∀ y ∈ Lp, y < R.program.length := fun y hy => hpn y (List.mem_append_right _ hy)
  obtain ⟨x₀, hx₀⟩ := Record.plusAt_some (Cat := Cat) (K := K) (r := P0) hl hold hT hWF.covered hcut
  have hin₀ : ∀ it ∈ A ++ B, it.InProgram R.program := by
    obtain ⟨cs, ct, hce, -, -, hin⟩ := hT _ (exprLegs_lt hcut)
    rw [hcut] at hce; cases hce
    exact fun it hit => hin it (by simpa using hit)
  have hneA : ∀ it ∈ A, it.word P0.program ≠ [] := fun it hit =>
    item_word_ne_of hWN (hin₀ it (List.mem_append_left _ hit))
  have hexI : ∀ j (hj : j < Ip.length), P0.exprs[R.exprs.length + j]? =
      some ((slNestCups P0.program Ip R.exprs.length c0 (itemsWord P0.program A).length)[j]'(by
        rw [length_slNestCups]; exact hj)) := by
    intro j hj
    have hj' : j < nestI.length := by rw [hnestI, length_slNestCups]; exact hj
    rw [hex, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, hnestI, hposI]
    exact List.getElem?_eq_getElem _
  have hI := slNestCups_expAt (Cat := Cat) (K := K) hT (A, B) Ip R.exprs.length c0 hneA hc0 hexI
    (fun y hy => hWN y (hpI y hy)) ⟨hx₀, hcut⟩
  rw [← hcI'] at hI
  have hlI : P0.exprLegs K cI = some ([], C ++ D) := by rw [hI.2, ← hCD]
  have hneC : ∀ it ∈ C, it.word P0.program ≠ [] := by
    obtain ⟨cs, ct, hce, -, -, hin⟩ := hT _ (exprLegs_lt hlI)
    rw [hlI] at hce; cases hce
    exact fun it hit => item_word_ne_of hWN (hin it (by simp [hit]))
  have hcn : cI < (R.exprs ++ nestI).length := by
    rw [hcI', List.length_append, hnestI, length_slNestCups]
    split <;> omega
  have hexL : ∀ j (hj : j < Lp.length), P0.exprs[(R.exprs ++ nestI).length + j]? =
      some ((slNestCups P0.program Lp (R.exprs ++ nestI).length cI (itemsWord P0.program C).length)[j]'(by
        rw [length_slNestCups]; exact hj)) := by
    intro j hj
    have hj' : j < nestL.length := by rw [hnestL, length_slNestCups]; exact hj
    rw [hex, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hnestL, hposL]
    exact List.getElem?_eq_getElem _
  have hL := slNestCups_expAt (Cat := Cat) (K := K) hT (C, D) Lp (R.exprs ++ nestI).length cI hneC hcn hexL
    (fun y hy => hWN y (hpL y hy)) ⟨hI.1, hlI⟩
  rw [← hc_l] at hL
  refine ⟨hlI, hL.2, ?_, ?_⟩
  · rw [nodeTagged_eq_of_plusAt hI.1, nodeTagged_eq_of_plusAt hx₀]; rfl
  · rw [nodeTagged_eq_of_plusAt hL.1, nodeTagged_eq_of_plusAt hI.1]; rfl

theorem sbItemsLen_side2b (ws : WordProgram) :
    sbItemsLen ws (r.sbSide2b d true) = sbItemsLen ws (r.sbSide2b d false) := by
  unfold sbSide2b; split <;> rfl

variable (Cat K) in
/-- **The facts of the record before the box for absorbing the cups of `W`**: the face `W`; the closed tree of the
leaf at its place, with the items `V` and its graft part (`Record.slTuG`), the trees and readings of the record before
the box (distinct keys, items read as sides of crossings and readout leaves), its facts along the row and the words
of its program; the box a map of the tree; the content of the rotated `W` an old node, with target items cut after
the blocks of `S_u B` (`Record.slRf₂_cut`); the pieces of the strings nodes of the program; the strings of `2b` and
of the trees of the left side as long as the items they stand for, as their pieces, and as the near sides of `I`;
the nodes of the items of the trees of the left side reached from the far sides of their crossings, and the letters
reached from the near sides of `I` reached from the items of the trees of the left side or from `2b`. -/
structure SLUncupFacts : Prop where
  hW : r.slIW d < r.faces.length
  hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
    some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2)
  hdarts : (r.stretches.map Prod.fst).Nodup
  hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d
  hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup
  hitems : ∀ f, f < (r.slPreBox ops R d).faces.length →
    ∀ it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)),
    (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops R d)) ∨
      (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops R d))
  htu : (r.slTu₀ d).ritems = r.slBoxV d ++ r.slTuG d
  hnV : (r.slV d).length = (r.slBoxV d).length
  hWF : Record.WrapFacts Cat K (r.slPreBox ops R d)
  hl : Cat.WordsListed R.program
  hold : Cat.OldWords R.program
  hWN : ∀ p < R.program.length, R.program.word p ≠ []
  hback : Backward R.program
  hslot : SlotOK (r.slTreeRec ops R d) (r.slTu₀ d)
  htgt : (runTgt (Cat.plusProgram R.program)
    (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCoarse ops scale d N).2.node) 0).length =
    mapTreeLen Cat R.program (r.slTu₀ d)
  hc0 : (r.slRf₂ ops d).2.node < R.exprs.length
  cut : ∃ T₁ T₂, (r.slPreBox ops R d).exprLegs K (r.slRf₂ ops d).2.node = some ([], T₁ ++ T₂) ∧
    (itemsWord R.program T₁).length = sbItemsLen R.program (r.slSegU d ++ r.slBs d) ∧
    (itemsWord R.program T₂).length = sbItemsLen R.program (r.slSegR d ++ r.slRho d ++ r.slA d)
  hpn : ∀ y ∈ r.sbIPieces d ++ r.sbLeftPieces d, y < R.program.length
  hFa : sbItemsLen R.program (r.sbSide2b d false) =
    sbItemsLen R.program (if r.graph.slSide d then r.slA d else r.slBs d)
  hFb : (itemsWord R.program (fwdItems (r.sbLeftPieces d))).length = sbItemsLen R.program (r.sbLeftItems d)
  hFc : sbItemsLen R.program (r.slFarL d) = sbItemsLen R.program (r.sbLeftItems d)
  hFe : sbItemsLen R.program (r.slNearI d) = sbItemsLen R.program (if r.graph.slSide d then r.slA d else r.slBs d)
  hFf : (itemsWord R.program (fwdItems (r.sbIPieces d))).length =
    sbItemsLen R.program (if r.graph.slSide d then r.slA d else r.slBs d)
  hreachL : ∀ it ∈ r.sbLeftItems d, ∀ q c o, R.program.getD q .empty = .letter c o →
    ProgReach R.program it.node q → ∃ it' ∈ r.slFarL d, ProgReach R.program it'.node q
  hreachI : ∀ it ∈ r.slNearI d, ∀ q c o, R.program.getD q .empty = .letter c o →
    ProgReach R.program it.node q → ∃ it' ∈ r.sbLeftItems d ++ r.sbSide2b d true, ProgReach R.program it'.node q

/-- The number of entries of `V` before the box. -/
abbrev slNVb : ℕ := (r.slBoxV d).length

/-- **The record with the cups of the trees of the left side absorbed** (see the head of the file). -/
def slLeftUncupped : Record :=
  if r.graph.slSide d then
    r.slStage ops scale R d N
      (keepIdx (List.range (r.slTu₀ d).ritems.length) (slRem (r.slNVb d + (r.slNI d).length) (r.slFL d).length))
      (r.slNK ops R d 0 (r.slNVb d) ++ r.slNK ops R d (r.slNVb d) (r.slNI d).length ++ r.slB2 d ++ r.slBoxSg d ++
        r.slBoxM d ++ []) (r.slCI ops R d)
      ([] ++ r.slLI d ++ (r.slFK ops R d (r.slNVb d) (r.slNI d).length ++ r.slFK ops R d 0 (r.slNVb d)))
  else
    r.slStage ops scale R d N (keepIdx (List.range (r.slTu₀ d).ritems.length) (slRem (r.slNVb d) (r.slLI d).length))
      (r.slNK ops R d 0 (r.slNVb d) ++ (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++
        r.slNK ops R d (r.slNVb d + (r.slLI d).length) (r.slB2 d).length)) (r.slCI ops R d)
      (r.slFK ops R d (r.slNVb d + (r.slLI d).length) (r.slB2 d).length ++ r.slFL d ++ r.slFK ops R d 0 (r.slNVb d))

/-- **The cups of `W` absorbed, for the leaf at `x`.** -/
theorem slUncups_x (F : SLUncupFacts Cat K ops scale r R d N) (hs : r.graph.slSide d = false) :
    List.IsChain (Record.RunLink Cat K)
      [r.slTreeBoxed ops scale R d N, r.slLeftUncupped ops scale R d N, r.slUncupped ops scale R d N]
      ∧ ∀ f < (r.slUncupped ops scale R d N).faces.length,
        (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
          (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
          (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length := by
  set P0 := r.slPreBox ops R d with hP0
  set S := r.slTreeRec ops R d with hS
  set t := r.slTu₀ d with ht
  set kf := r.slBoxKf ops R d with hkf
  set iW := r.slIW d with hiW
  set nV := r.slNVb d with hnV
  set a := (r.slLI d).length with ha
  set b := (r.slB2 d).length with hb
  set bnd := P0.sbKeyBound with hbnd
  set cI := r.slCI ops R d with hcI
  set cL := (r.slCupExprs ops R d).2 with hc_l
  set c0 := (r.slRf₂ ops d).2.node with hc0
  set Ip := r.sbIPieces d with hIp
  set Lp := r.sbLeftPieces d with hLp
  have hfl : P0.faces.length = r.faces.length := slPreBox_faces_length ops r R d
  have hW : iW < r.faces.length := F.hW
  have hW' : iW < P0.faces.length := by rw [hfl]; exact hW
  have hSW : iW < S.faces.length := hW'
  -- the items of the closed tree
  have htx : t.ritems = r.slBoxV d ++ r.slLI d ++ r.slB2 d := by rw [F.htu]; simp [slTuG, hs]
  have hn : t.ritems.length = nV + a + b := by rw [htx]; simp only [List.length_append]; rfl
  have hperm : (r.slPreRead d).Perm ((r.slBoxV d ++ r.slLI d ++ r.slB2 d) ++
      (r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d)) := by
    rw [slPreRead_blocks_x r d hs]
    have := List.Perm.append_left (r.slBoxV d ++ r.slLI d)
      (List.perm_append_comm (l₁ := r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d) (l₂ := r.slB2 d))
    simpa only [List.append_assoc] using this
  have twin : ∀ {f : ℕ}, f < P0.faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading (P0.faces.getD f ([], [], 0)) → it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, itemKC it' = itemKC it := fun {_} hf {_} hit hκ =>
    slTwin ops r R d F.hidx F.hdarts F.hE F.hkeys F.hitems hf hit hκ
  obtain ⟨hout, hnd, hsub⟩ := slOut_W ops r R d hW F.hWF.keyed hperm htx twin
  have houtO := slOut_other ops r R d hW F.hWF.keyed hsub twin
  have hS0 := slTreeBoxed_eq_stage ops scale r R d N (List.getElem?_eq_some_iff.mp F.hidx).1 hW houtO
  have hrd := slBoxedRead_x ops r R d hs F.htu hnd hout
  -- the keys
  have hkfi : ∀ x y, kf x = kf y → x = y := fun x y h => by simp only [hkf, slBoxKf] at h; omega
  have hge : ∀ j, bnd ≤ kf j := slFreshKey_ge ops r R d
  have holdK : ∀ it ∈ r.slPreRead d, it.key < bnd := fun it h =>
    slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (g := iW)
      (by rw [slPreBox_reading_W ops r R d hW]; exact h))
  have oldF : ∀ (rem : List ℕ) (it : RItem), it.key < bnd → it.key ∉ rem.map kf := fun rem it h hm => by
    obtain ⟨j, -, e⟩ := List.mem_map.mp hm
    have := hge j; omega
  have nkF : ∀ (o m : ℕ) (rem : List ℕ), (∀ i < m, o + i ∉ rem) → ∀ it,
      it ∈ r.slNK ops R d o m ∨ it ∈ r.slFK ops R d o m → it.key ∉ rem.map kf := by
    intro o m rem hr it h hm
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hm
    have hk : ∃ i < m, it.key = kf (o + i) := by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_slNK ops r R d h; exact ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_slFK ops r R d h; exact ⟨i, hi, rfl⟩
    obtain ⟨i, hi, hk⟩ := hk
    rw [hk] at e
    exact hr i hi (hkfi _ _ e ▸ hj)
  have hO : ∀ f < S.faces.length, f ≠ iW → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)), it.key < bnd :=
    fun f _ _ it h => slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (r := P0) h)
  have hmemR : ∀ it, it ∈ r.slFL d ∨ it ∈ r.slBoxSg d ∨ it ∈ r.slBoxM d ∨ it ∈ r.slNI d ∨ it ∈ r.slLI d ∨
      it ∈ r.slB2 d ∨ it ∈ r.slBoxV d → it ∈ r.slPreRead d := by
    intro it h; rw [slPreRead_blocks_x r d hs]; simp only [List.mem_append]; tauto
  -- the contents
  obtain ⟨T₁, T₂, hcut, hT₁, hT₂⟩ := F.cut
  have hcut' : P0.exprLegs K c0 = some ([], (T₁ ++ T₂) ++ []) := by rw [List.append_nil]; exact hcut
  have hposI : r.slPosI R d = (itemsWord R.program (T₁ ++ T₂)).length := by
    simp only [slPosI, hs, Bool.false_eq_true, ↓reduceIte, itemsWord_app, List.length_append, hT₁, hT₂,
      sbItemsLen_append]
    omega
  have hposL : r.slPosL R d = (itemsWord R.program T₁).length := by
    simp only [slPosL, hs, Bool.false_eq_true, ↓reduceIte, hT₁]
  obtain ⟨hlI, hlL, hgI, hgL⟩ := slCupContents ops r R d F.hWF F.hl F.hold F.hWN F.hc0 F.hpn hcut' hposI
    (C := T₁) (D := T₂ ++ fwdItems Ip ++ dualRevItems Ip) (by simp only [List.append_assoc, List.append_nil]; rfl) hposL
  have hT := F.hWF.typed
  have hinT : ∀ it ∈ T₁ ++ T₂, it.InProgram R.program := by
    obtain ⟨cs, ct, hce, -, -, hin⟩ := hT _ (exprLegs_lt hcut)
    rw [hcut] at hce; cases hce
    exact fun it hit => hin it (by simpa using hit)
  have hpI : ∀ y ∈ Ip, y < R.program.length := fun y hy => F.hpn y (List.mem_append_left _ hy)
  have hpL : ∀ y ∈ Lp, y < R.program.length := fun y hy => F.hpn y (List.mem_append_right _ hy)
  obtain ⟨hfI, hdI⟩ := inProgram_pieces hpI
  obtain ⟨hfL, hdL⟩ := inProgram_pieces hpL
  -- the words, block by block
  obtain ⟨tW, htW, hwW⟩ := F.hWF.words iW hW'
  rw [slPreBox_content_W ops r R d hW, hlL] at htW
  cases htW
  rw [slPreBox_reading_W ops r R d hW, slPreRead_blocks_x r d hs] at hwW
  have wlen : ∀ l : List RItem, ((l.map (r.slRl d)).flatMap P0.itemWord).length = sbItemsLen R.program l :=
    fun l => wordLen_map_relabel P0 _ _ l
  have hVd : r.slBoxV d = (r.slSegU d ++ r.sbSide2b d false).map (r.slRl d) := by simp [slBoxV, hs]
  have lV : ((r.slBoxV d).flatMap P0.itemWord).length = (itemsWord R.program T₁).length := by
    rw [hVd, wlen, sbItemsLen_append, hT₁, sbItemsLen_append, F.hFa]; simp [hs]
  have lLI : ((r.slLI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Lp)).length := by
    rw [wlen, F.hFb]
  have lFL : ((r.slFL d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Lp)).length := by
    rw [wlen, len_dualRev, F.hFb, F.hFc]
  have lB2 : ((r.slB2 d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Ip)).length := by
    rw [wlen, len_dualRev, F.hFf, sbItemsLen_side2b, F.hFa]
  have lNI : ((r.slNI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Ip)).length := by
    rw [wlen, F.hFf, F.hFe]
  simp only [itemsWord_app, List.flatMap_append, List.append_assoc] at hwW
  obtain ⟨E1, hwW⟩ := List.append_inj hwW lV.symm
  obtain ⟨E2, hwW⟩ := List.append_inj hwW lLI.symm
  obtain ⟨E3, hwW⟩ := List.append_inj hwW lFL.symm
  have E4 : itemsWord R.program (T₂ ++ fwdItems Ip ++ dualRevItems Ip) =
      (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slB2 d).flatMap P0.itemWord := by
    simp only [itemsWord_app, List.flatMap_append, List.append_assoc]; exact hwW
  have hwW' : itemsWord R.program T₂ ++ (itemsWord R.program (fwdItems Ip) ++ itemsWord R.program (dualRevItems Ip)) =
      ((r.slBoxSg d).flatMap P0.itemWord ++ (r.slBoxM d).flatMap P0.itemWord) ++
        ((r.slNI d).flatMap P0.itemWord ++ (r.slB2 d).flatMap P0.itemWord) := by
    simp only [List.append_assoc]; exact hwW
  obtain ⟨E5, hwW''⟩ := List.append_inj' hwW' (by simp [lNI, lB2])
  obtain ⟨E6, E7⟩ := List.append_inj hwW'' lNI.symm
  -- the counts
  have cnt : ∀ {l : List Item} {l' : List RItem}, (∀ it ∈ l, it.InProgram R.program) →
      itemsWord R.program l = l'.flatMap P0.itemWord →
      Cat.pLen R.program (Cat.ports R.program l) = (Record.itemSlots Cat S l').length :=
    fun hl hw => pLen_eq_slots (S := S) (Pb := P0) rfl hl hw
  have ndV : (r.slNK ops R d 0 nV).map RItem.node = (r.slBoxV d).map RItem.node :=
    slNK_nodes ops r R d (A := []) (C := r.slLI d ++ r.slB2 d) (by rw [htx]; simp)
  have ndLI : (r.slNK ops R d nV a).map RItem.node = (r.slLI d).map RItem.node :=
    slNK_nodes ops r R d (A := r.slBoxV d) (C := r.slB2 d) htx
  have ndB2 : (r.slNK ops R d (nV + a) b).map RItem.node = (r.slB2 d).map RItem.node := by
    have := slNK_nodes ops r R d (A := r.slBoxV d ++ r.slLI d) (B := r.slB2 d) (C := []) (by rw [htx]; simp)
    rw [List.length_append] at this
    exact this
  have ctagS : Record.nodeTagged Cat K S = Record.nodeTagged Cat K P0 := nodeTagged_congr rfl rfl
  have inA : ∀ {l l' : List Item}, (∀ it ∈ l, it.InProgram R.program) → (∀ it ∈ l', it.InProgram R.program) →
      ∀ it ∈ l ++ l', it.InProgram R.program := fun h h' it hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact h it hit
    · exact h' it hit
  have inT₁ : ∀ it ∈ T₁, it.InProgram R.program := fun it h => hinT it (List.mem_append_left _ h)
  have inT₂ : ∀ it ∈ T₂, it.InProgram R.program := fun it h => hinT it (List.mem_append_right _ h)
  have eSrc1 : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem nV a) false
      (r.slNK ops R d 0 nV) (r.slFL d) (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b)
      (r.slFK ops R d (nV + a) b) (r.slFK ops R d 0 nV) cL (r.slCB ops scale d N) =
      r.slTreeBoxed ops scale R d N := by
    rw [hS0, hrd]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far, hn, slFK_add]
    simp only [uncupHalves, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rfl
  -- the first step: the cups of the trees of the left side
  have H1 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (List.range t.ritems.length) (slRem nV a) bnd false (r.slNK ops R d 0 nV) (r.slFL d)
    (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b) (r.slFK ops R d (nV + a) b)
    (r.slFK ops R d 0 nV) cL cI (r.slCB ops scale d N) (T₁, T₂ ++ fwdItems Ip ++ dualRevItems Ip) Lp hSW
    (fun j hj => by rw [mem_slRem] at hj; simp; omega) (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => nkF (nV + a) b _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => nkF (nV + a) b _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgL)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hlI 0).2)
    ((cnt inT₁ E1).trans (slots_of_nodes S ndV.symm))
    ((cnt (inA (inA inT₂ hfI) hdI) E4).trans (slots_of_nodes S (by simp only [List.map_append, ndB2])))
    ((pLen_dualRev hpL).symm.trans (cnt hdL E3))
    (by
      rw [freshKs_near, slots_of_nodes S ndLI]
      exact (cnt hfL E2).symm.trans ((pLen_dualRev hpL).symm.trans (cnt hdL E3)))
    (fun f hf => by
      rw [eSrc1]
      exact slTreeBoxed_tgtLen ops scale r R d N F.hWF F.hl F.hold F.hback F.hslot F.htgt f hf)
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have hnV' : nV = (r.slBoxV d).length := rfl
      have ha' : a = (r.slLI d).length := rfl
      have hj' : j = (r.slBoxV d).length + (j - nV) := by omega
      rw [hj', tItem_block htx (i := j - nV) (by omega)] at hR
      have hmem : (r.slLI d)[j - nV]'(by omega) ∈ r.slLI d := List.getElem_mem _
      obtain ⟨it, hit, he⟩ := List.mem_map.mp hmem
      rw [← he, relabel_node] at hR
      obtain ⟨it', hit', hR'⟩ := F.hreachL it hit q c o hco hR
      refine ⟨(r.slRl d it').node, itemNodes_stage_B ?_, by rw [relabel_node]; exact hR'⟩
      simp only [List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem hit')))
  have eTgt1 : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem nV a)
      (r.slNK ops R d 0 nV) (r.slFL d) (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b)
      (r.slFK ops R d (nV + a) b) (r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) =
      r.slLeftUncupped ops scale R d N := by
    simp only [slLeftUncupped, hs, Bool.false_eq_true, ↓reduceIte]
    rfl
  have eMid : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf (keepIdx (List.range t.ritems.length) (slRem nV a))
      (slRem (nV + a) b) true (r.slNK ops R d 0 nV ++ r.slBoxSg d ++ r.slBoxM d) (r.slNI d) [] []
      (r.slFL d ++ r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) =
      Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem nV a)
      (r.slNK ops R d 0 nV) (r.slFL d) (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b)
      (r.slFK ops R d (nV + a) b) (r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) := by
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far]
    simp only [uncupHalves, ↓reduceIte, List.append_assoc, List.append_nil, List.nil_append]
  have eEnd : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (keepIdx (List.range t.ritems.length) (slRem nV a))
      (slRem (nV + a) b) (r.slNK ops R d 0 nV ++ r.slBoxSg d ++ r.slBoxM d) (r.slNI d) [] []
      (r.slFL d ++ r.slFK ops R d 0 nV) c0 (r.slCB ops scale d N) = r.slUncupped ops scale R d N := by
    rw [slUncupped_eq_stage, slVNear_eq, slVFar_eq, slBoxCr_x r d hs]
    have h0 : r.slNV₀ d = nV := F.hnV
    have hk : keepIdx (keepIdx (List.range t.ritems.length) (slRem nV a)) (slRem (nV + a) b) = List.range nV := by
      rw [hn, keep_range_mid, keep_after_mid]
    rw [h0]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [hk]
    simp only [List.append_assoc, List.append_nil, List.nil_append]
    rfl
  have hB2 : ∀ it ∈ r.slB2 d, ∃ k < nV, (tItem t k).node = it.node := by
    intro it h
    have htV : t.ritems = [] ++ r.slBoxV d ++ (r.slLI d ++ r.slB2 d) := by rw [htx]; simp
    unfold slB2 sbSide2b at h
    have hVd' := hVd
    unfold sbSide2b at hVd'
    cases hsI : (r.sbParts d).sI.1 with
    | none => rw [hsI] at h; simp at h
    | some p =>
      rw [hsI] at h hVd'
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      have hk : (r.slSegU d).length < (r.slBoxV d).length := by rw [hVd']; simp
      refine ⟨(r.slSegU d).length, hk, ?_⟩
      have := tItem_block htV (i := (r.slSegU d).length) hk
      simp only [List.length_nil, Nat.zero_add] at this
      rw [this]
      simp only [hVd', List.map_append, List.map_cons, List.map_nil]
      rw [List.getElem_append_right (by simp)]
      simp [relabel_node]
  -- the second step: the cups of the string of `I`
  have H2 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (keepIdx (List.range t.ritems.length) (slRem nV a)) (slRem (nV + a) b) bnd true
    (r.slNK ops R d 0 nV ++ r.slBoxSg d ++ r.slBoxM d) (r.slNI d) [] [] (r.slFL d ++ r.slFK ops R d 0 nV)
    cI c0 (r.slCB ops scale d N) (T₁ ++ T₂, []) Ip hSW
    (fun j hj => by
      rw [mem_slRem] at hj
      simp only [keepIdx, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_slRem]
      omega)
    (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgI)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hcut' 0).2)
    ((cnt (l' := r.slBoxV d ++ r.slBoxSg d ++ r.slBoxM d) hinT (by
        rw [itemsWord_app]
        exact (congrArg₂ (· ++ ·) E1 E5).trans (by simp only [List.flatMap_append, List.append_assoc]; rfl))).trans
      (slots_of_nodes S (by simp only [List.map_append, ndV])))
    (cnt (l := []) (l' := []) (fun _ h => absurd h (List.not_mem_nil)) rfl)
    (cnt hfI E6)
    (by
      rw [freshKs_near, slots_of_nodes S ndB2]
      exact (cnt hdI E7).symm.trans ((pLen_dualRev hpI).trans (cnt hfI E6)))
    (fun f hf => by
      rw [eMid]
      exact H1.tgtLen' f (by simpa [Record.boxStage] using hf))
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have hnV' : nV = (r.slBoxV d).length := rfl
      have ha' : a = (r.slLI d).length := rfl
      have hb' : b = (r.slB2 d).length := rfl
      have htB : t.ritems = (r.slBoxV d ++ r.slLI d) ++ r.slB2 d ++ [] := by rw [htx]; simp
      have hj' : j = (r.slBoxV d ++ r.slLI d).length + (j - (nV + a)) := by simp only [List.length_append]; omega
      rw [hj', tItem_block htB (i := j - (nV + a)) (by omega)] at hR
      obtain ⟨k, hk, hkn⟩ := hB2 _ (List.getElem_mem _)
      refine ⟨_, itemNodes_stage_W hSW (it := ⟨kf (0 + k), some false, (tItem t (0 + k)).node⟩) ?_, ?_⟩
      · simp only [List.mem_append]
        exact .inl (.inl (.inl (slNK_mem ops r R d hk)))
      · simp only [Nat.zero_add, hkn]; exact hR)
  refine ⟨List.IsChain.cons_cons (eSrc1 ▸ eTgt1 ▸ H1.runLink)
    (List.IsChain.cons_cons (eTgt1 ▸ eEnd ▸ eMid ▸ H2.runLink) (List.IsChain.singleton _)), fun f hf => ?_⟩
  have hf' : f < S.faces.length + 1 := by
    rw [← eEnd] at hf; simpa [Record.boxStage] using hf
  have h := H2.tgtLen' f (by simpa [Record.boxStage] using hf')
  rw [eEnd] at h
  exact h

/-- **The cups of `W` absorbed, for the leaf at `y`.** -/
theorem slUncups_y (F : SLUncupFacts Cat K ops scale r R d N) (hs : r.graph.slSide d = true) :
    List.IsChain (Record.RunLink Cat K)
      [r.slTreeBoxed ops scale R d N, r.slLeftUncupped ops scale R d N, r.slUncupped ops scale R d N]
      ∧ ∀ f < (r.slUncupped ops scale R d N).faces.length,
        (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
          (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
          (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length := by
  set P0 := r.slPreBox ops R d with hP0
  set S := r.slTreeRec ops R d with hS
  set t := r.slTu₀ d with ht
  set kf := r.slBoxKf ops R d with hkf
  set iW := r.slIW d with hiW
  set nV := r.slNVb d with hnV
  set a := (r.slNI d).length with ha
  set b := (r.slFL d).length with hb
  set bnd := P0.sbKeyBound with hbnd
  set cI := r.slCI ops R d with hcI
  set cL := (r.slCupExprs ops R d).2 with hc_l
  set c0 := (r.slRf₂ ops d).2.node with hc0
  set Ip := r.sbIPieces d with hIp
  set Lp := r.sbLeftPieces d with hLp
  have hfl : P0.faces.length = r.faces.length := slPreBox_faces_length ops r R d
  have hW : iW < r.faces.length := F.hW
  have hW' : iW < P0.faces.length := by rw [hfl]; exact hW
  have hSW : iW < S.faces.length := hW'
  have hnV' : nV = (r.slBoxV d).length := rfl
  have ha' : a = (r.slNI d).length := rfl
  have hb' : b = (r.slFL d).length := rfl
  -- the items of the closed tree
  have hty : t.ritems = r.slBoxV d ++ r.slNI d ++ r.slFL d := by rw [F.htu]; simp [slTuG, hs]
  have hn : t.ritems.length = nV + a + b := by rw [hty]; simp only [List.length_append]; rfl
  have hperm : (r.slPreRead d).Perm ((r.slBoxV d ++ r.slNI d ++ r.slFL d) ++
      (r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d)) := by
    rw [slPreRead_blocks_y r d hs]
    have := List.Perm.append_left (r.slBoxV d ++ r.slNI d)
      (List.perm_append_comm (l₁ := r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d) (l₂ := r.slFL d))
    simpa only [List.append_assoc] using this
  have twin : ∀ {f : ℕ}, f < P0.faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading (P0.faces.getD f ([], [], 0)) → it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, itemKC it' = itemKC it := fun {_} hf {_} hit hκ =>
    slTwin ops r R d F.hidx F.hdarts F.hE F.hkeys F.hitems hf hit hκ
  obtain ⟨hout, hnd, hsub⟩ := slOut_W ops r R d hW F.hWF.keyed hperm hty twin
  have houtO := slOut_other ops r R d hW F.hWF.keyed hsub twin
  have hS0 := slTreeBoxed_eq_stage ops scale r R d N (List.getElem?_eq_some_iff.mp F.hidx).1 hW houtO
  have hrd := slBoxedRead_y ops r R d hs F.htu hnd hout
  -- the keys
  have hkfi : ∀ x y, kf x = kf y → x = y := fun x y h => by simp only [hkf, slBoxKf] at h; omega
  have hge : ∀ j, bnd ≤ kf j := slFreshKey_ge ops r R d
  have holdK : ∀ it ∈ r.slPreRead d, it.key < bnd := fun it h =>
    slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (g := iW)
      (by rw [slPreBox_reading_W ops r R d hW]; exact h))
  have oldF : ∀ (rem : List ℕ) (it : RItem), it.key < bnd → it.key ∉ rem.map kf := fun rem it h hm => by
    obtain ⟨j, -, e⟩ := List.mem_map.mp hm
    have := hge j; omega
  have nkF : ∀ (o m : ℕ) (rem : List ℕ), (∀ i < m, o + i ∉ rem) → ∀ it,
      it ∈ r.slNK ops R d o m ∨ it ∈ r.slFK ops R d o m → it.key ∉ rem.map kf := by
    intro o m rem hr it h hm
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hm
    have hk : ∃ i < m, it.key = kf (o + i) := by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_slNK ops r R d h; exact ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_slFK ops r R d h; exact ⟨i, hi, rfl⟩
    obtain ⟨i, hi, hk⟩ := hk
    rw [hk] at e
    exact hr i hi (hkfi _ _ e ▸ hj)
  have hO : ∀ f < S.faces.length, f ≠ iW → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)), it.key < bnd :=
    fun f _ _ it h => slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (r := P0) h)
  have hmemR : ∀ it, it ∈ r.slB2 d ∨ it ∈ r.slBoxSg d ∨ it ∈ r.slBoxM d ∨ it ∈ r.slLI d ∨ it ∈ r.slNI d ∨
      it ∈ r.slFL d ∨ it ∈ r.slBoxV d → it ∈ r.slPreRead d := by
    intro it h; rw [slPreRead_blocks_y r d hs]; simp only [List.mem_append]; tauto
  -- the contents
  obtain ⟨T₁, T₂, hcut, hT₁, hT₂⟩ := F.cut
  have hposI : r.slPosI R d = (itemsWord R.program T₁).length := by
    simp only [slPosI, hs, ↓reduceIte, hT₁]
  have hfIl : (itemsWord R.program (fwdItems Ip)).length = sbItemsLen R.program (r.slA d) := by
    rw [F.hFf]; simp [hs]
  have hposL : r.slPosL R d =
      (itemsWord R.program (T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂)).length := by
    simp only [slPosL, hs, ↓reduceIte, itemsWord_app, List.length_append, hT₁, hT₂, sbItemsLen_append,
      len_dualRev, hfIl]
    omega
  obtain ⟨hlI, hlL, hgI, hgL⟩ := slCupContents ops r R d F.hWF F.hl F.hold F.hWN F.hc0 F.hpn hcut hposI
    (C := T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂) (D := []) (by simp only [List.append_nil]; rfl) hposL
  have hT := F.hWF.typed
  have hinT : ∀ it ∈ T₁ ++ T₂, it.InProgram R.program := by
    obtain ⟨cs, ct, hce, -, -, hin⟩ := hT _ (exprLegs_lt hcut)
    rw [hcut] at hce; cases hce
    exact fun it hit => hin it (by simpa using hit)
  have hpI : ∀ y ∈ Ip, y < R.program.length := fun y hy => F.hpn y (List.mem_append_left _ hy)
  have hpL : ∀ y ∈ Lp, y < R.program.length := fun y hy => F.hpn y (List.mem_append_right _ hy)
  obtain ⟨hfI, hdI⟩ := inProgram_pieces hpI
  obtain ⟨hfL, hdL⟩ := inProgram_pieces hpL
  have inA : ∀ {l l' : List Item}, (∀ it ∈ l, it.InProgram R.program) → (∀ it ∈ l', it.InProgram R.program) →
      ∀ it ∈ l ++ l', it.InProgram R.program := fun h h' it hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact h it hit
    · exact h' it hit
  have inT₁ : ∀ it ∈ T₁, it.InProgram R.program := fun it h => hinT it (List.mem_append_left _ h)
  have inT₂ : ∀ it ∈ T₂, it.InProgram R.program := fun it h => hinT it (List.mem_append_right _ h)
  have inC : ∀ it ∈ T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂, it.InProgram R.program :=
    inA (inA (inA inT₁ hfI) hdI) inT₂
  -- the words, block by block
  obtain ⟨tW, htW, hwW⟩ := F.hWF.words iW hW'
  rw [slPreBox_content_W ops r R d hW, hlL] at htW
  cases htW
  rw [slPreBox_reading_W ops r R d hW, slPreRead_blocks_y r d hs] at hwW
  have wlen : ∀ l : List RItem, ((l.map (r.slRl d)).flatMap P0.itemWord).length = sbItemsLen R.program l :=
    fun l => wordLen_map_relabel P0 _ _ l
  have hMd : r.slBoxM d = (r.slRho d ++ r.sbSide2b d false).map (r.slRl d) := by simp [slBoxM, hs]
  have lLI : ((r.slLI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Lp)).length := by
    rw [wlen, F.hFb]
  have lFL : ((r.slFL d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Lp)).length := by
    rw [wlen, len_dualRev, F.hFb, F.hFc]
  have lB2 : ((r.slB2 d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Ip)).length := by
    rw [wlen, len_dualRev, F.hFf, sbItemsLen_side2b, F.hFa]
  have lNI : ((r.slNI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Ip)).length := by
    rw [wlen, F.hFf, F.hFe]
  have lT₂ : ((r.slBoxSg d ++ r.slBoxM d).flatMap P0.itemWord).length = (itemsWord R.program T₂).length := by
    rw [List.flatMap_append, List.length_append, hMd, wlen, slBoxSg, wlen, hT₂]
    simp only [sbItemsLen_append]
    rw [F.hFa]
    simp only [hs, ↓reduceIte]
    omega
  have hw1 : itemsWord R.program (T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂) ++
      (itemsWord R.program (fwdItems Lp) ++ itemsWord R.program (dualRevItems Lp)) =
      (r.slBoxV d ++ r.slNI d ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d).flatMap P0.itemWord ++
        ((r.slLI d).flatMap P0.itemWord ++ (r.slFL d).flatMap P0.itemWord) := by
    simp only [itemsWord_app, List.flatMap_append, List.append_assoc, List.append_nil] at hwW ⊢
    exact hwW
  obtain ⟨EC, hw2⟩ := List.append_inj' hw1 (by simp only [List.length_append, lLI, lFL])
  obtain ⟨E2, E3⟩ := List.append_inj hw2 lLI.symm
  have hw3 : (itemsWord R.program T₁ ++ itemsWord R.program (fwdItems Ip)) ++
      itemsWord R.program (dualRevItems Ip) ++ itemsWord R.program T₂ =
      ((r.slBoxV d).flatMap P0.itemWord ++ (r.slNI d).flatMap P0.itemWord) ++ (r.slB2 d).flatMap P0.itemWord ++
        (r.slBoxSg d ++ r.slBoxM d).flatMap P0.itemWord := by
    simp only [itemsWord_app, List.flatMap_append, List.append_assoc] at EC ⊢
    exact EC
  obtain ⟨hw4, E5⟩ := List.append_inj' hw3 lT₂.symm
  obtain ⟨hw5, E7⟩ := List.append_inj' hw4 lB2.symm
  obtain ⟨E1, E6⟩ := List.append_inj' hw5 lNI.symm
  -- the counts
  have cnt : ∀ {l : List Item} {l' : List RItem}, (∀ it ∈ l, it.InProgram R.program) →
      itemsWord R.program l = l'.flatMap P0.itemWord →
      Cat.pLen R.program (Cat.ports R.program l) = (Record.itemSlots Cat S l').length :=
    fun hl hw => pLen_eq_slots (S := S) (Pb := P0) rfl hl hw
  have ndV : (r.slNK ops R d 0 nV).map RItem.node = (r.slBoxV d).map RItem.node :=
    slNK_nodes ops r R d (A := []) (C := r.slNI d ++ r.slFL d) (by rw [hty]; simp)
  have ndNI : (r.slNK ops R d nV a).map RItem.node = (r.slNI d).map RItem.node :=
    slNK_nodes ops r R d (A := r.slBoxV d) (C := r.slFL d) hty
  have ndFL : (r.slNK ops R d (nV + a) b).map RItem.node = (r.slFL d).map RItem.node := by
    have := slNK_nodes ops r R d (A := r.slBoxV d ++ r.slNI d) (B := r.slFL d) (C := []) (by rw [hty]; simp)
    rw [List.length_append] at this
    exact this
  have ctagS : Record.nodeTagged Cat K S = Record.nodeTagged Cat K P0 := nodeTagged_congr rfl rfl
  have eSrc1 : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem (nV + a) b) true
      (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
      (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cL (r.slCB ops scale d N) =
      r.slTreeBoxed ops scale R d N := by
    rw [hS0, hrd]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far, hn, slFK_add]
    simp only [uncupHalves, ↓reduceIte, List.append_assoc, List.append_nil, List.nil_append]
    rfl
  -- the first step: the cups of the trees of the left side
  have H1 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (List.range t.ritems.length) (slRem (nV + a) b) bnd true
    (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
    (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cL cI (r.slCB ops scale d N)
    (T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂, []) Lp hSW
    (fun j hj => by rw [mem_slRem] at hj; simp; omega) (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => nkF nV a _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => nkF nV a _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgL)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hlI 0).2)
    ((cnt inC EC).trans (slots_of_nodes S (by simp only [List.map_append, ndV, ndNI])))
    (cnt (l := []) (l' := []) (fun _ h => absurd h (List.not_mem_nil)) rfl)
    (cnt hfL E2)
    (by
      rw [freshKs_near, slots_of_nodes S ndFL]
      exact (cnt hdL E3).symm.trans ((pLen_dualRev hpL).trans (cnt hfL E2)))
    (fun f hf => by
      rw [eSrc1]
      exact slTreeBoxed_tgtLen ops scale r R d N F.hWF F.hl F.hold F.hback F.hslot F.htgt f hf)
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have htB : t.ritems = (r.slBoxV d ++ r.slNI d) ++ r.slFL d ++ [] := by rw [hty]; simp
      have hj' : j = (r.slBoxV d ++ r.slNI d).length + (j - (nV + a)) := by simp only [List.length_append]; omega
      rw [hj', tItem_block htB (i := j - (nV + a)) (by omega)] at hR
      have hmem : (r.slFL d)[j - (nV + a)]'(by omega) ∈ r.slFL d := List.getElem_mem _
      obtain ⟨itf, hitf, he⟩ := List.mem_map.mp hmem
      obtain ⟨itn, hitn, hnode⟩ := sbStretchFar_node _ _ _ itf hitf
      rw [slNearJI] at hitn
      have hin : r.slRl d itn ∈ r.slBoxV d ++ r.slNI d := by
        rcases List.mem_append.mp hitn with h | h
        · refine List.mem_append_left _ ?_
          simp only [slBoxV, hs, ↓reduceIte, List.map_append, List.mem_append]
          exact .inr (List.mem_map_of_mem h)
        · exact List.mem_append_right _ (List.mem_map_of_mem h)
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
      have htk : tItem t k = r.slRl d itn := by
        have htA : t.ritems = [] ++ (r.slBoxV d ++ r.slNI d) ++ r.slFL d := by rw [hty]; simp
        have := tItem_block htA (i := k) hk
        simpa [hke] using this
      have hkn : (tItem t k).node = (tItem t ((r.slBoxV d ++ r.slNI d).length + (j - (nV + a)))).node := by
        rw [htk, tItem_block htB (i := j - (nV + a)) (by omega), ← he, relabel_node, relabel_node, hnode]
      rw [← tItem_block htB (i := j - (nV + a)) (by omega), ← hkn] at hR
      simp only [List.length_append] at hk
      by_cases hkv : k < nV
      · refine ⟨_, itemNodes_stage_W hSW (it := ⟨kf (0 + k), some false, (tItem t (0 + k)).node⟩) ?_,
          by simpa using hR⟩
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (slNK_mem ops r R d hkv)))))
      · have hk2 : k - nV < a := by omega
        refine ⟨_, itemNodes_stage_W hSW (it := ⟨kf (nV + (k - nV)), some false,
          (tItem t (nV + (k - nV))).node⟩) ?_, by rw [show nV + (k - nV) = k by omega]; exact hR⟩
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inr (slNK_mem ops r R d hk2))))))
  have eTgt1 : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem (nV + a) b)
      (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
      (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) =
      r.slLeftUncupped ops scale R d N := by
    simp only [slLeftUncupped, hs, ↓reduceIte]
    rfl
  have eMid : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf
      (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a) false
      (r.slNK ops R d 0 nV) (r.slB2 d) (r.slBoxSg d ++ r.slBoxM d) (r.slLI d) (r.slFK ops R d 0 nV)
      cI (r.slCB ops scale d N) =
      Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem (nV + a) b)
      (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
      (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) := by
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far]
    simp only [uncupHalves, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.append_nil, List.nil_append]
  have eEnd : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf
      (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a)
      (r.slNK ops R d 0 nV) (r.slB2 d) (r.slBoxSg d ++ r.slBoxM d) (r.slLI d) (r.slFK ops R d 0 nV)
      c0 (r.slCB ops scale d N) = r.slUncupped ops scale R d N := by
    rw [slUncupped_eq_stage, slVNear_eq, slVFar_eq, slBoxCr_y r d hs]
    have h0 : r.slNV₀ d = nV := F.hnV
    have hk : keepIdx (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a) = List.range nV := by
      rw [hn, keep_range_last, keep_range_last]
    rw [h0]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [hk]
  -- the second step: the cups of the string of `I`
  have H2 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a) bnd false
    (r.slNK ops R d 0 nV) (r.slB2 d) (r.slBoxSg d ++ r.slBoxM d) (r.slLI d) (r.slFK ops R d 0 nV)
    cI c0 (r.slCB ops scale d N) (T₁, T₂) Ip hSW
    (fun j hj => by
      rw [mem_slRem] at hj
      simp only [keepIdx, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_slRem]
      omega)
    (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgI)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hcut 0).2)
    ((cnt inT₁ E1).trans (slots_of_nodes S ndV.symm))
    (cnt inT₂ E5)
    ((pLen_dualRev hpI).symm.trans (cnt hdI E7))
    (by
      rw [freshKs_near, slots_of_nodes S ndNI]
      exact (cnt hfI E6).symm.trans ((pLen_dualRev hpI).symm.trans (cnt hdI E7)))
    (fun f hf => by
      rw [eMid]
      exact H1.tgtLen' f (by simpa [Record.boxStage] using hf))
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have hj' : j = (r.slBoxV d).length + (j - nV) := by omega
      rw [hj', tItem_block hty (i := j - nV) (by omega)] at hR
      have hmem : (r.slNI d)[j - nV]'(by omega) ∈ r.slNI d := List.getElem_mem _
      obtain ⟨it, hit, he⟩ := List.mem_map.mp hmem
      rw [← he, relabel_node] at hR
      obtain ⟨it', hit', hR'⟩ := F.hreachI it hit q c o hco hR
      refine ⟨(r.slRl d it').node, itemNodes_stage_B ?_, by rw [relabel_node]; exact hR'⟩
      rcases List.mem_append.mp hit' with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
  refine ⟨List.IsChain.cons_cons (eSrc1 ▸ eTgt1 ▸ H1.runLink)
    (List.IsChain.cons_cons (eTgt1 ▸ eEnd ▸ eMid ▸ H2.runLink) (List.IsChain.singleton _)), fun f hf => ?_⟩
  have hf' : f < S.faces.length + 1 := by
    rw [← eEnd] at hf; simpa [Record.boxStage] using hf
  have h := H2.tgtLen' f (by simpa [Record.boxStage] using hf')
  rw [eEnd] at h
  exact h

/-- **The cups of `W` absorbed into the box keep the runs** (see the head of the file): the row from the record with
the closed tree of the leaf in the box to the record with the cups absorbed. -/
theorem slUncups_links (F : SLUncupFacts Cat K ops scale r R d N) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slTreeBoxed ops scale R d N :: rs) ∧
      rs.getLastD (r.slTreeBoxed ops scale R d N) = r.slUncupped ops scale R d N := by
  refine ⟨[r.slLeftUncupped ops scale R d N, r.slUncupped ops scale R d N], ?_, rfl⟩
  cases hs : r.graph.slSide d
  · exact (slUncups_x ops scale r R d N F hs).1
  · exact (slUncups_y ops scale r R d N F hs).1

/-- **The targets of the faces of the record with the cups absorbed are as long as their readings.** -/
theorem slUncupped_tgtLen (F : SLUncupFacts Cat K ops scale r R d N) :
    ∀ f < (r.slUncupped ops scale R d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length := by
  cases hs : r.graph.slSide d
  · exact (slUncups_x ops scale r R d N F hs).2
  · exact (slUncups_y ops scale r R d N F hs).2

end Boxed

end Record

end SymPlGH.Paper.Section14Record
