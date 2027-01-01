module

public import SymPlGH.Paper.Section14DiscBitsInduct
public import SymPlGH.Paper.Section14DiscBitsCloseNodes
public import SymPlGH.Paper.Section14DiscBitsJuxt
public import SymPlGH.Paper.Section14DiscBitsDetached
public import SymPlGH.Paper.Section14DiscBitsFixed
public import SymPlGH.Paper.Section14CompositeClosed
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRoot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameExpand
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix

/-!
# The marked wires of the parts of a node from those of the earlier nodes (Section 14.10, Lemma 14.55, Stage B)

At a record with the hypotheses of the value of `D⁺` (`ValueHyps`), every node of the expressions marks wires as its
expansion with markers does when the earlier nodes do (`nodeBitsIncl_step`): one theorem per kind of node, with the
facts of the record on the items of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}

variable (Cat leg K r) in
/-- **The marking of the wires through the parts of the node `j` from those of the earlier nodes.** -/
def NodeBitsStep (j : ℕ) (hj : j < r.exprs.length) : Prop :=
  (∀ j', NodeBitsIncl Cat r.program (if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
      (if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none)) →
    NodeBitsIncl Cat r.program
      (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩) j r.exprs[j])
      (Cat.nodePlus r.program (Cat.legTag r.program) K (r.exprLegs K)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j r.exprs[j])

/-- The expansion with markers of an earlier node. -/
theorem plusAt_nodeTagged {a : ℕ} {x : CExpr P.R.signature} (h : r.plusAt Cat (Cat.legTag r.program) K a = some x) :
    Record.nodeTagged Cat K r a = x := by
  unfold Record.nodeTagged
  change (r.plusAt Cat (Cat.legTag r.program) K a).getD _ = x
  rw [h]
  rfl

theorem length_pws (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (Cat.pws ws ps).length = Cat.pLen ws ps := by
  simp only [PlusCatalogue.pws, PlusCatalogue.pLen, List.length_flatMap]
  rfl


/-- **The marking of the wires through a detached tree** at the node `j`, from the facts of the tree: its nodes
below the program, the ports of its items below the colour nodes, and its covering. -/
theorem nodeBitsStep_detached (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hB : Backward r.program) {j : ℕ} (hj : j < r.exprs.length) {t : RTree} {w : ℕ} (he : r.exprs[j] = .detached t w)
    (hb : t.NodesBelow r.program.length)
    (hYn : ∀ l, t.items = some l → ∀ q ∈ Cat.ports r.program (dualItems l), q.1 < Cat.n1 r.program)
    (htc : ∀ mm, (K.detached t r.program w).src = [mm] → Cat.TreeCovered r.program (Cat.side mm) t) :
    NodeBitsStep Cat K leg r j hj := by
  intro _
  rw [he]
  exact nodeBitsIncl_detached_tagged (Cat := Cat) (ws := r.program) (leg := leg) (K := K) (legs := r.exprLegs K)
    (G := Record.gapPlan Cat K r) (env := fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
    (oenv := fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) (i := j)
    hl hold hB t w hb hYn htc

/-- The letters of the first items of a list of items that spell `k` letters are the first `k` letters of the list. -/
theorem itemsWord_split_fst {ws : WordProgram} {k : ℕ} {l : List Item} {c : List Item × List Item}
    (h : splitItems ws k l = some c) {A B : Word} (hl : itemsWord ws l = A ++ B) (hA : A.length = k) :
    itemsWord ws c.1 = A := by
  obtain ⟨e, hk⟩ := splitItems_spec ws k l c h
  rw [e, show itemsWord ws (c.1 ++ c.2) = itemsWord ws c.1 ++ itemsWord ws c.2 by simp [itemsWord]] at hl
  exact (List.append_inj hl (by omega)).1

/-- **A side of a rotation at a record** (`Record.RotSide`) is a side node of the expansion with markers: the identity
of the string of a node `p`, or the inverse map `β` of it past a wire, whose string is that of the dual of the first
`k` letters of the target of the map `jj` of the form. -/
theorem sideNode_of (H : ValueHyps Cat dimE K wk m leg r) (hcov : r.Covered Cat K) {i jj k t : ℕ}
    (hside : r.RotSide i k t) {x xJ : List Item × List Item} {c cJ : List Item × List Item}
    (hx : r.exprLegs K t = some x) (hxJ : r.exprLegs K jj = some xJ)
    (hcJ : splitItems r.program k xJ.2 = some cJ) (hc : splitItems r.program k x.2 = some c)
    (hcw : itemsWord r.program c.1 = WordNode.dualWord (itemsWord r.program cJ.1)) :
    SideNode Cat r.program (Cat.legTag r.program) K (r.exprLegs K)
      (fun j' => if j' < i then r.plusAt Cat (Cat.legTag r.program) K j' else none) jj k t := by
  obtain ⟨hti, p, hp, hk, hcase⟩ := hside
  have htl : t < r.exprs.length := Record.exprLegs_lt hx
  have hjl : jj < r.exprs.length := Record.exprLegs_lt hxJ
  -- the string of `p` is that of the dual of the first `k` letters of the target of the map
  have hlast : (∃ B, itemsWord r.program x.2 = r.program.word p ++ B) →
      ∀ lJ cJ', r.exprLegs K jj = some lJ → splitItems r.program k lJ.2 = some cJ' →
        WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ'.1)) = Cat.flatW (r.program.word p) := by
    rintro ⟨B, hB⟩ lJ cJ' h1 h2
    rw [hxJ] at h1
    obtain rfl := Option.some.inj h1
    rw [hcJ] at h2
    obtain rfl := Option.some.inj h2
    have hwp : r.program.word p = WordNode.dualWord (itemsWord r.program cJ.1) := by
      rw [← hcw]; exact (itemsWord_split_fst hc hB hk).symm
    have hsJ := (splitItems_spec r.program k xJ.2 cJ hcJ).1
    have hin : ∀ it ∈ cJ.1, it.InProgram r.program := fun it h =>
      inprog H jj hjl xJ hxJ it (List.mem_append_right _ (by rw [hsJ]; exact List.mem_append_left _ h))
    rw [pws_ports H.pieces H.laws.dims.wl _ hin, hwp, flatW_dual H.laws.dims.wl]
  rcases hcase with hid | ⟨w, htr⟩
  · have het : r.exprs[t] = .ident p := by rw [List.getElem?_eq_getElem htl] at hid; exact Option.some.inj hid
    have hlt : r.exprLegs K t = some ([.node p false], [.node p false]) := by
      rw [exprLegs_eq K r t htl, het]; rfl
    refine ⟨p, hp, hk, Or.inl ⟨hlt, ?_⟩⟩
    dsimp only; rw [if_pos hti, plusAt_eq Cat (Cat.legTag r.program) K r t htl, het]; rfl
  · have het : r.exprs[t] = .transport p w true := by
      rw [List.getElem?_eq_getElem htl] at htr; exact Option.some.inj htr
    have hcv := hcov _ (het ▸ List.getElem_mem htl)
    have hsrc : (K.transport (r.program.word p) w true).src = [K.wire w] ++ r.program.word p := by
      obtain ⟨-, ⟨M, nn, -, -, hV, -⟩ | ⟨N, nn, -, -, -, -, -, hV, -⟩⟩ := hcv
      · simp only [if_true] at hV; exact hV.1
      · exact hV
    have hlt : r.exprLegs K t = some (kitItems r.program p false (K.transport (r.program.word p) w true).src,
        kitItems r.program p true (K.transport (r.program.word p) w true).tgt) := by
      rw [exprLegs_eq K r t htl, het]; rfl
    refine ⟨p, hp, hk, Or.inr ⟨w, hsrc, hlt, ?_, ?_⟩⟩
    · dsimp only; rw [if_pos hti, plusAt_eq Cat (Cat.legTag r.program) K r t htl, het]; rfl
    · refine hlast ⟨itemsWord r.program
        (((K.transport (r.program.word p) w true).tgt.drop (r.program.word p).length).map Item.wire), ?_⟩
      rw [hx] at hlt
      obtain rfl := Option.some.inj hlt
      simp [kitItems, itemsWord, Item.word]

/-- **Every node marks wires as its expansion with markers when the earlier nodes do** (Lemma 14.55, Stage B), at a
record with the hypotheses of the value, its items off the colour wires, its words listed and old, covered. -/
theorem nodeBitsIncl_step (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hcov : r.Covered Cat K) :
    ∀ j (hj : j < r.exprs.length), NodeBitsStep Cat K leg r j hj := by
  intro j hj henv
  have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
      discLetters Cat r.program l = Cat.flatW (itemsWord r.program l) :=
    pws_ports H.pieces H.laws.dims.wl
  have hL := exprLegs_eq K r j hj
  obtain ⟨src', tgt', hLj, -, -, hin⟩ := H.typed j hj
  rw [hLj] at hL
  have hncj := hnc j src' tgt' hLj
  -- the parts of an earlier node
  have hok : ∀ a la, r.exprLegs K a = some la →
      PartsOK Cat r.program (if a < j then Record.partsAt Cat leg K r a else ⟨none, none, none⟩) la.1 la.2 := by
    intro a la hla
    by_cases ha : a < j
    · rw [if_pos ha]; exact parts_ok H hnc a (Record.exprLegs_lt hla) la.1 la.2 hla
    · rw [if_neg ha]; exact partsOK_none Cat r.program _ _
  generalize hej : r.exprs[j] = e at hL
  cases e with
  | cup p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hp : p < r.program.length := by simpa [Item.InProgram] using hin (.node p false) (by simp)
      exact nodeBitsIncl_cup leg (Cat.legTag r.program) K _ _ _ _ j p hp (listed_flatW (Cat := Cat) _)
  | ident p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hp : p < r.program.length := by simpa [Item.InProgram] using hin (.node p false) (by simp)
      exact nodeBitsIncl_ident leg (Cat.legTag r.program) K _ _ _ _ j p hp
  | close a n p => exact nodeBitsIncl_close leg (Cat.legTag r.program) K _ _ _ _ j a n p (henv a)
  | apply mm a => exact nodeBitsIncl_apply Cat r.program leg (Cat.legTag r.program) K _ _ _ _ j mm a (henv a) (henv mm)
  | bend a n => exact nodeBitsIncl_bend Cat r.program leg (Cat.legTag r.program) K _ _ _ _ j hl a n (henv a)
  | scalar c0 a => exact henv a
  | transport p w inv => exact nodeBitsIncl_none Cat r.program _
  | fixed t s g =>
      exact nodeBitsIncl_fixed Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j t s g
        (fun o a ha => bitRel_legTag Cat r.program j 0 o ha)
  | fixedMap t s g =>
      exact nodeBitsIncl_fixedMap Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j t s g
        (fun o a ha => bitRel_legTag Cat r.program j 0 o ha)
  | juxt a b =>
      exact nodeBitsIncl_juxt Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j a b (henv a) (henv b)
  | mtensor a b =>
      exact nodeBitsIncl_mtensor Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j a b (henv a) (henv b)
  | detached t w =>
      have hmem : ENode.detached t w ∈ r.exprs := hej ▸ List.getElem_mem hj
      obtain ⟨m0, hm0, -, -, -, hc0⟩ := hcov _ hmem
      have h := nodeBitsStep_detached (leg := leg) hl hold H.back hj hej (H.below _ hmem)
        (fun l ht q hq => PlusCatalogue.ports_low (Cat := Cat) _
          (inProgram_of_mem_dualItems (items_inProgram_covered Cat r.program (Cat.side m0) t l hc0 ht)) q hq)
        (fun mm hs => by rw [hs] at hm0; cases hm0; exact hc0) henv
      rwa [hej] at h
  | rotMap tR tL jj k =>
      obtain ⟨src, tgt, hLi, -⟩ := H.typed j hj
      obtain ⟨xR, xL, xJ, cJ, cR, cL, cLt, cRt, -, -, -, hxR, hxL, hxJ, hcJ, -, -, hcLt, hcRt,
        ⟨-, -, -, -, t5, t6⟩, -, -⟩ := rotMap_legs_disc K r hj hej hLi
      have hrs := H.rots j tR tL jj k (by rw [List.getElem?_eq_getElem hj, hej])
      exact nodeBitsIncl_rotMap Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j H.laws.fold hl tR tL jj k
        (henv jj) (fun xJ' lJ hx hlJ => by
          obtain ⟨-, hx'⟩ := envSome' hx
          rw [← plusAt_nodeTagged hx', (Record.nodeTagged_lengths hl hold H.typed hcov hlJ 0).2]
          exact (length_pws r.program _).symm)
        (sideNode_of H hcov hrs.1 hxR hxJ hcJ hcRt t6) (sideNode_of H hcov hrs.2 hxL hxJ hcJ hcLt t5)
  | rotate a k =>
      refine nodeBitsIncl_rotate leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j a k (henv a) (fun x hx => ?_)
        (fun la c _ _ => listed_pws Cat r.program hl _)
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨xa, hxa, hxc⟩ := hL
      obtain ⟨ha, hxa'⟩ := envSome' hxa
      split_ifs at hxc with hx1
      rw [if_pos ha] at hx
      rw [← plusAt_nodeTagged hx, (Record.nodeTagged_lengths hl hold H.typed hcov hxa' 0).1, hx1]
      rfl
  | mcomp a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨xa, hxa, yb, hyb, hxy⟩ := hL
      obtain ⟨ha, hxa'⟩ := envSome' hxa
      obtain ⟨hb, hyb'⟩ := envSome' hyb
      split_ifs at hxy with hw
      have okb := hok b yb hyb'
      rw [if_pos hb] at okb
      refine nodeBitsIncl_mcomp Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j a b (henv a) (henv b)
        (fun t ht => ?_) (fun Δ t xx _ ht hxx => ?_)
      · rw [if_pos hb] at ht
        exact (okb.2.2 t ht).1
      · rw [if_pos hb] at ht
        rw [if_pos ha] at hxx
        rw [← plusAt_nodeTagged hxx, (Record.nodeTagged_lengths hl hold H.typed hcov hxa' 0).2,
          (okb.2.2 t ht).2.2.1]
        have hw' : discLetters Cat r.program xa.2 = discLetters Cat r.program yb.1 := by
          rw [hLe _ (fun it h => inprog H a (Record.exprLegs_lt hxa') xa hxa' it (List.mem_append_right _ h)),
            hLe _ (fun it h => inprog H b (Record.exprLegs_lt hyb') yb hyb' it (List.mem_append_left _ h)), hw]
        rw [← hw']
        exact (length_pws r.program _).symm
  | placeCup p a n =>
      have hp : p < r.program.length := by
        replace hL := hL.symm
        unfold ENode.legs at hL
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
        obtain ⟨x, hx, c, hc, hxc⟩ := hL
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxc.symm
        simpa [Item.InProgram] using hin (.node p false) (by simp)
      have hXc : ∀ w ∈ Cat.flatW (r.program.word p), ¬ (plusKinds Cat r.program).colour w := by
        replace hL := hL.symm
        unfold ENode.legs at hL
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
        obtain ⟨x, hx, c, hc, hxc⟩ := hL
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxc.symm
        have e2 : discLetters Cat r.program [Item.node p false, Item.node p true] =
            Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)) := by
          rw [hLe _ (by simp [Item.InProgram, hp])]
          simp [itemsWord, Item.word, flatW_append, flatW_dual H.laws.dims.wl]
        intro w hw
        exact hncj w (by
          simp only [discLetters_append, List.mem_append]
          right; left; right; rw [e2]; exact List.mem_append_left _ hw)
      refine nodeBitsIncl_placeCup Cat r.program leg (Cat.legTag r.program) K (r.exprLegs K) (Record.gapPlan Cat K r)
        (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j p a n (henv a)
        (fun la hla => hok a la hla) (fun Δ hΔ => ?_) hp hXc
        (cupBlocks_flatten Cat r.program H.laws.dims.wl H.back hp _)
      by_cases ha : a < j
      · rw [if_pos ha] at hΔ
        have hal : a < r.exprs.length := by omega
        exact piecesLen_of_partsDen Cat r.program ((nodes_val H hnc hrot a hal).1 Δ hΔ).1
      · rw [if_neg ha] at hΔ; cases hΔ

end SymPlGH.Paper.Section14Composite
