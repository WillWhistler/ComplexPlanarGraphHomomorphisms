module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubNewLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubTreeBoxed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNormPairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksUnitChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNodeShape
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14CompositeTreeCutsTree

/-!
# The final digon: the chains of the nodes from the cutoff on, through the box of the hub (Lemma 14.23, Lemma 14.40)

At a record of the run in the final digon with the leaf at `y`, put the closed tree `th₀` of the hub into the box of
the hub. Take a node `q` of the program from the cutoff `n₀` of the normal form of the hub on. Its strings are not
empty (`Record.flatWord_pos`). It falls into one of two classes (`slHubBoxed_late_cases_of`).

* It occurs in no content of a face before and in no item after: all its occurrences stand in the box. The nodes of
  `th₀` and of its removed crossings lie below `n₀`. When the tree of the hub in normal form is not the empty equality
  tensor, a node of that normal form occurs at one place of it (`norm_sites`), so its occurrences at the ports of the
  items of the normal form are one or paired by its map (`hcase_of_treeQSite`), and any two of its occurrences in the
  box are chained (`coarseBox_normNode_chain'`); a later node has no occurrence at those ports, and any two of its
  occurrences in the box are chained (`coarseBox_lateNode_chain`). The box with no legs reads no node, and any two
  occurrences in it are chained (`unitCoarse_node_chain`). (`slHubBox_box_chained`.)
* It occurs nowhere in the box and in no port of an item of `th₀`. A letter there occurs nowhere along the box of the
  hub (`slHubRec_newLetters_of`), so it has no block; any other node is no shared leaf, and its chains carry over from
  the record before (`Record.TreeBox.newNode_of_old`).

So any two occurrences of `q` after the box are chained (`slHubBox_newNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
/-- **Any two occurrences in the box of the hub of a node from the cutoff on are chained**, when they all stand in
the box (see the head of the file). -/
theorem slHubBox_box_chained (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (x : Input D) (r r' : Record) (d N N' : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    {q : ℕ} (hq0 : (r.sbParts d).sLL.2.length ≤ q) (hq : q < (r.slHubRec ops scale r' d N).program.length)
    {B B' : OccBlock}
    (hB : OccAtO Cat (r.slHubRec ops scale r' d N).program
      (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) 0
      (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) B)
    (hB' : OccAtO Cat (r.slHubRec ops scale r' d N).program
      (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) 0
      (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) B') :
    ChainX Cat (r.slHubRec ops scale r' d N).program
      (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) 0
      (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) B B' := by
  have hI := hH.1
  have hI' := hH'.1
  have hH'₀ := hH'
  obtain ⟨-, -, -, -, -, -, -, -, -, nm₁, Dt₁, _, _, st₁, -, -, -, hon', -, -⟩ := hH'₀
  have hBk : Backward (r.slHubRec ops scale r' d N).program := hI'.backward
  have hQl' : 0 < Cat.qLen (r.slHubRec ops scale r' d N).program
      (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) :=
    Record.flatWord_pos hSp hon' hI'.wordsNonempty q hq
  have hQl : 0 < Record.itemLen Cat (r.slHubRec ops scale r' d N) q := by
    rw [itemLen_eq_qLen hq]; exact hQl'
  -- the closed tree of the hub lies below the cutoff
  have hth : (r.slTh₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTh₀_eq r d hfin, if_pos hside]; exact (Record.sl_pre_x hI d).1
  have hqs : ∀ y ∈ (r.slTh₀ d).contour, y.1 < q := fun y hy =>
    lt_of_lt_of_le (RTree.contour_below _ hth y hy) hq0
  have hqc : ∀ y ∈ (r.slTh₀ d).clearStubs.contour, y.1 < q := fun y hy =>
    lt_of_lt_of_le (RTree.contour_below _ (RTree.nodesBelow_clearStubs _ hth) y hy) hq0
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hlenS : (r.sbParts d).sLL.2.length ≤ (r.slHubRec ops scale r' d N).program.length := by
    have h1 := Record.sl_sLL_le hI d
    show _ ≤ r'.program.length
    rw [hmore, List.length_append]; omega
  have hwne : ∀ y ∈ (r.slTh₀ d).contour, (r.slHubRec ops scale r' d N).program.word y.1 ≠ [] := fun y hy =>
    hI'.wordsNonempty y.1 (lt_of_lt_of_le (RTree.contour_below _ hth y hy) hlenS)
  cases hne0 : (r.slHubTree d).isEmptyEquality
  · -- the box regrouped along the contour of the closed tree
    obtain ⟨hne, hnd0, hcl, hk, hmine, hRext, hT, hsome, hcol, hok, hw, -, -, -, hcov⟩ :=
      slHubBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    have hsh : TreeCatShape (r.slHubRec ops scale r' d N).program (r.slHubTree d) :=
      treeCatShape_of_nodeShape _ (Record.slHubTree_readoutsNodeShape hI hR hNS d ⟨more, hmore⟩)
    obtain ⟨⟨ta, hta⟩, -⟩ := coarseBox_items_sim ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
      (r.slStubs d) (r.slRf₃ ops scale d N).1 hne hnd0 hcl hk hmine hRext hT hsome hcol hok hw hF hBk
      (n₀ := 0) (Nat.zero_le _) hwne
    obtain ⟨xE, hxE⟩ := hsome _ (Record.exprLegs_lt hta)
    have hX : Record.ExpAt Cat K (r.slHubRec ops scale r' d N)
        (coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
          (r.slRf₃ ops scale d N).1).2.node xE ta := ⟨hxE, hta⟩
    have e := nodeTagged_of_expAt hX
    rw [slBoxH_eq ops scale r d N N' hne0, e] at hB hB' ⊢
    -- the normal form of the hub
    set s : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hs
    have hx := Record.sl_pre_x hI d
    have hBs : Backward s.1 := (Record.sb_sLL_spec hI d).2.1
    have hHT : r.slHubTree d = ((r.slTx d).norm s).1 := by
      unfold Record.slHubTree; rw [if_pos hside, Record.slParts_nx]
    obtain ⟨-, hbelow, -⟩ := RTree.norm_spec shadedKit₀ false (r.slTx d) s hBs hx.1 hx.2.1 hx.2.2
    obtain ⟨mb, hmb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
    have hny : r.slProgram d = (r.slParts d).nx.2.1.1 ++ mb := by
      show (r.slParts d).ny.2.1.1 = _
      rw [Record.slParts_ny, hmb]
    have hnxS : ∃ more', (r.slHubRec ops scale r' d N).program = ((r.slTx d).norm s).2.1.1 ++ more' :=
      ⟨mb ++ more, by
        show r'.program = _
        rw [hmore, hny, List.append_assoc]; rfl⟩
    by_cases hlt : q < (r.slParts d).nx.2.1.1.length
    · -- a node of the normal form of the hub
      obtain ⟨m3, hm3⟩ := Record.slRf₃_prog ops scale r d N
      have hqr : q < (r.slRf₃ ops scale d N).1.program.length := by
        rw [hm3, List.length_append, hny, List.length_append]; omega
      have hsite : TreeQSite Cat (r.slHubRec ops scale r' d N).program q (r.slHubTree d) := by
        rw [hHT]
        exact (norm_sites hF hBk shadedKit₀ false hq (r.slTx d) s s.1.length hBs hx.1 le_rfl hx.2.1 hx.2.2
          hnxS).2 hq0 hlt
      exact coarseBox_normNode_chain' ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
        (r.slRf₃ ops scale d N).1 hne hnd0 hcl hk hmine hRext hT hsome hcol hok hw hF hBk hcov hsh hq hQl hqr hqc hqs
        (fun l hl L w R' kd L' w' R'' kd' h1 h2 h3 h4 =>
          (hcase_of_treeQSite hF hBk hq hQl' hw hsite l hl L w R' kd L' w' R'' kd' h1 h2 h3 h4).imp id And.right)
        hX hB hB'
    · -- a node after the normal form of the hub
      have hY0 : ∀ l, (r.slHubTree d).items = some l → ∀ w ∈ Cat.ports (r.slHubRec ops scale r' d N).program
          (dualItems l), portOccs (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) w = [] := by
        intro l hl
        refine (ports_free_of_lt hF hBk hq l fun it hit => ?_).2
        obtain ⟨i, b, rfl⟩ := RTree.items_allNodes _ l hl it hit
        rw [hHT] at hl
        have := SymPlGH.Paper.Section14Composite.rtree_items_inProgram (ws := ((r.slTx d).norm s).2.1.1) _ hbelow l hl _ hit
        simp only [Item.InProgram] at this
        have e : (r.slParts d).nx.2.1.1.length = ((r.slTx d).norm s).2.1.1.length := rfl
        exact ⟨i, b, rfl, by omega⟩
      exact coarseBox_lateNode_chain ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
        (r.slRf₃ ops scale d N).1 hne hnd0 hcl hk hmine hRext hT hsome hcol hok hw hF hBk hcov hsh hq hQl hqc hqs hY0
        hX hB hB'
  · -- the box with no legs
    obtain ⟨hcs, hnd0, hk, hmine, hRext, hT, hsome, hw₀⟩ :=
      slHubBox_unit_inputs D Cat K Kt letters decs PM ops test scale laws hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    obtain ⟨xE, ta, hX, -⟩ := unitCoarse_facts (Cat := Cat) ops (r.slTh₀ d) (r.slStubs d)
      (r.slRf₃ ops scale d N).1 hcs hnd0 hk hmine hRext hT hsome hw₀ (n₀ := 0) (Nat.zero_le _)
    have e := nodeTagged_of_expAt hX
    rw [slBoxH_eq_unit ops scale r d N N' hne0, e] at hB hB' ⊢
    exact unitCoarse_node_chain ops (r.slTh₀ d) (r.slStubs d) (r.slRf₃ ops scale d N).1 hcs hnd0 hk hmine hRext hT
      hsome hF hBk hq hQl hqs hX hB hB'

set_option maxHeartbeats 2000000 in
/-- **The chains of the nodes from the cutoff of the normal form of the hub on, through the box of the hub** (see the
head of the file): the chains field of `SLHubBoxAt`. -/
theorem slHubBox_newNodes (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters)
    (x : Input D) (r r' : Record) (d N N' : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hPG : PlusInv Cat K (r.slGrow d)) (hR : r.ReadoutsSplit)
    (hNS : r.ReadoutsNodeShape) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    PlusRunInvW Cat K (r.slHubRec ops scale r' d N) → ∀ π,
      Record.TreeBox Cat K (r.slHubRec ops scale r' d N) (r.slHubBoxed ops scale r' d N N') (r.slTh₀ d)
        (r.slHubKf ops scale r' d N) π →
      ∀ q, (r.sbParts d).sLL.2.length ≤ q → q < (r.slHubRec ops scale r' d N).program.length → ∀ B B',
        Record.WBlockAt Cat K (r.slHubBoxed ops scale r' d N N') q B →
        Record.WBlockAt Cat K (r.slHubBoxed ops scale r' d N N') q B' →
        Record.WChainLinked Cat K (r.slHubBoxed ops scale r' d N N') q B B' := by
  intro hr π H
  have hI' := hH'.1
  have hH'₀ := hH'
  obtain ⟨-, -, -, -, -, -, -, -, -, nm₁, Dt₁, _, _, st₁, -, -, -, hon', -, -⟩ := hH'₀
  obtain ⟨hi, -, hslot, -, hinj, hfk, -, -, hnodes⟩ :=
    slHubRec_link_inputs D Cat K Kt letters decs PM ops test scale hWL hOW x r r' d N hH ha hR hop hH' hcov' hfin hside
  have hsdF : ∀ i, i < (r.slTh₀ d).ritems.length →
      (Record.crossingInvs (r.slHubBoxed ops scale r' d N N')).lookup (r.slHubKf ops scale r' d N i) =
        some (!Record.sideDual (r.slHubRec ops scale r' d N) (tItem (r.slTh₀ d) i).key (tItem (r.slTh₀ d) i).sideCode) :=
    fun i hi' => Record.treeBoxed_lookup_fresh hi hinj hfk hi'
  have hsdO : ∀ κ, κ ∉ (r.slTh₀ d).keys → (∀ i, i < (r.slTh₀ d).ritems.length → κ ≠ r.slHubKf ops scale r' d N i) →
      (Record.crossingInvs (r.slHubBoxed ops scale r' d N N')).lookup κ =
        (Record.crossingInvs (r.slHubRec ops scale r' d N)).lookup κ :=
    fun κ hκ hf => Record.treeBoxed_lookup_old hi hκ hf
  have hnd : ∀ i, i < (r.slTh₀ d).ritems.length →
      (tItem (r.slTh₀ d) i).node < (r.slHubRec ops scale r' d N).program.length :=
    fun i hi' => slotOK_ritems_lt _ hslot _ (tItem_mem hi')
  have hc : Record.faceContent (r.slHubBoxed ops scale r' d N N') (r.slHubRec ops scale r' d N).faces.length =
      (r.slBoxH ops scale d N N').2.node := by
    unfold Record.faceContent Record.slHubBoxed; rw [Record.treeBoxed_getD_box]
  have htb : tbBox Cat K (r.slHubRec ops scale r' d N) (r.slHubBoxed ops scale r' d N N') =
      Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node := by
    unfold tbBox; rw [hc, H.nodeTagged_eq]
  intro q hq0 hq B B' h1 h2
  refine H.newNodes_of_cases (n₀ := (r.sbParts d).sLL.2.length) (fun q hq0 hq' => ?_) q hq0
    (by rw [H.prog]; exact hq) B B' h1 h2
  have hqS : q < (r.slHubRec ops scale r' d N).program.length := by rw [← H.prog]; exact hq'
  rcases slHubBoxed_late_cases_of laws hK PL M hbl hBF hCat hNew hFR hF hH ha hPG hop hH' hcov' hfin hside hN hN'
      hq0 hqS with ⟨hold, hitems⟩ | ⟨hbox0, hitem0⟩
  · -- all the occurrences in the box
    refine .inl ⟨H.blocks_in_box hold hitems, fun B B' hB hB' => ?_⟩
    rw [htb] at hB hB' ⊢
    exact slHubBox_box_chained laws hK hBF hF hWL hOW hSp x r r' d N N' hH ha hR hNS hop hH' hcov' hfin hside hN hN'
      hq0 hqS hB hB'
  · -- no occurrence in the box nor at the items of the tree
    right
    intro B B' hb hb'
    by_cases hlet : ∃ c o, (r.slHubRec ops scale r' d N).program.getD q .empty = .letter c o
    · -- a letter has no block
      exfalso
      obtain ⟨hfL, -, hitL⟩ := slHubRec_newLetters_of laws hK PL M hbl hBF hCat hNew hFR hF hWL hOW hH ha hop hH'
        hcov' hfin hside hN hN' q hq0 hlet
      have hpos : 0 < ((Cat.plusProgram (r.slHubRec ops scale r' d N).program).word
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)).length :=
        Record.flatWord_pos hSp hon' hI'.wordsNonempty q hqS
      cases B with
      | content f X =>
        by_cases hf : f < (r.slHubRec ops scale r' d N).faces.length
        · obtain ⟨-, hO⟩ := (H.block_old_iff hf X).mp hb
          exact hfL f hf 0 _ (occLetter_of_occAt hpos hO)
        · have hfe : f = (r.slHubRec ops scale r' d N).faces.length := by
            have := hb.1; rw [H.flen] at this; omega
          subst hfe
          exact hbox0 X hb
      | side κ c off rev =>
        obtain ⟨-, p', hp', ho⟩ := hb
        rw [H.prog] at ho
        have hz : portOccs (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program p',
              Record.sideDual (r.slHubBoxed ops scale r' d N N') κ c) = [] := by
          rcases hp' with hcr | ⟨d', hrd⟩
          · rcases (H.crossNew κ p').mp hcr with ⟨hc0, -⟩ | ⟨i, hi', -, rfl⟩
            · exact hitL p' (.inl ⟨κ, hc0⟩) _
            · exact hitL _ (.inr (.inr ⟨i, hi', rfl⟩)) _
          · exact hitL p' (.inr (.inl ⟨κ, d', ((H.readNew κ p' d').mp hrd).1⟩)) _
        rw [hz] at ho
        simp at ho
    · -- any other node: its chains carry over
      have hn : 0 < Record.itemLen Cat (r.slHubRec ops scale r' d N) q := by
        rw [itemLen_eq_qLen hqS]; exact Record.flatWord_pos hSp hon' hI'.wordsNonempty q hqS
      have hsh : ¬ Record.SharedLeaf K (r.slHubBoxed ops scale r' d N N') q := by
        rintro ⟨⟨c, o, hco, -⟩, -⟩
        rw [H.prog] at hco
        exact hlet ⟨c, o, hco⟩
      exact H.newNode_of_old hsdF hsdO hnd hr (hnodes _) hqS hn hsh hbox0 hitem0 B B' hb hb'

end Row

end SymPlGH.Paper.Section14Record
