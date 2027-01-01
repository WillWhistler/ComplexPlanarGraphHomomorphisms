module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLateNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksLateChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNormPairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksUnitChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksFreshPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsCoveredShrink
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14CompositeTreeCutsTree

/-!
# The chains of the nodes from the cutoff on, through the box of the leaf (Lemma 14.23, Lemma 14.40; Lemma 14.22)

At a record of the run where the shaded doubled leaf applies, put the closed tree `tu₀` of the leaf into the box of the
leaf (`Record.slTreeBoxed`). Take a node `q` of the program from the cutoff `n₀ = |sLL|` of the normal forms on. Every
occurrence of `q` after the box stands in the box (`Record.slTreeBoxed_late_blocks`), so it remains to chain any two
occurrences of `q` in the box (`slLeafBox_box_chained`):

* when the tree of the leaf in normal form is not the empty equality tensor, a node of that normal form occurs at one
  place of it (`norm_sites`), so its occurrences at the ports of the items of the normal form are one or paired by its
  map (`hcase_of_treeQSite`), and any two of its occurrences in the box are chained (`coarseBox_normNode_chain'`);
  any other node has no occurrence at those ports (`dualPorts_free_of_treeQFree` for the normal form of the other end
  written before it, `ports_free_of_lt` for a node written after it), and any two of its occurrences in the box are
  chained (`coarseBox_lateNode_chain`);
* the box with no legs reads no node, and any two occurrences in it are chained (`unitCoarse_node_chain`).

So the chains of the nodes from the cutoff on hold through the box of the leaf (`slTreeBoxedChains_holds`: the
statement `SLTreeBoxedChainsAt`).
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
/-- **Any two occurrences in the box of the leaf of a node from the cutoff on are chained** (see the head of the
file). -/
theorem slLeafBox_box_chained (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedLeaf d) (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d)) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    {q : ℕ} (hq0 : (r.sbParts d).sLL.2.length ≤ q) (hq : q < (r.slPreBox ops r' d).program.length)
    {B B' : OccBlock}
    (hB : OccAtO Cat (r.slPreBox ops r' d).program
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0
      (Cat.flatAddr (r.slPreBox ops r' d).program q) B)
    (hB' : OccAtO Cat (r.slPreBox ops r' d).program
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0
      (Cat.flatAddr (r.slPreBox ops r' d).program q) B') :
    ChainX Cat (r.slPreBox ops r' d).program
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0
      (Cat.flatAddr (r.slPreBox ops r' d).program q) B B' := by
  have hI := hH.1
  have hI' := hH'.1
  have hH'₀ := hH'
  obtain ⟨-, -, -, -, -, -, -, -, -, nm₁, Dt₁, _, _, st₁, -, -, -, hon', -, -⟩ := hH'₀
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  set S := r.slPreBox ops r' d with hSd
  have hBk : Backward S.program := hI'.backward
  have hQl' : 0 < Cat.qLen S.program (Cat.flatAddr S.program q) :=
    Record.flatWord_pos hSp hon' hI'.wordsNonempty q hq
  have hQl : 0 < Record.itemLen Cat S q := by
    rw [itemLen_eq_qLen hq]; exact hQl'
  -- the closed tree of the leaf lies below the cutoff
  have hTu : (r.slTu₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact (Record.sl_pre_x hI d).1
    · rw [Record.slTu₀_side_true r d hs]; exact (Record.sl_pre_y₀ hI d).1
  have hqs : ∀ y ∈ (r.slTu₀ d).contour, y.1 < q := fun y hy =>
    lt_of_lt_of_le (RTree.contour_below _ hTu y hy) hq0
  have hqc : ∀ y ∈ (r.slTu₀ d).clearStubs.contour, y.1 < q := fun y hy =>
    lt_of_lt_of_le (RTree.contour_below _ (RTree.nodesBelow_clearStubs _ hTu) y hy) hq0
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hlenS : (r.sbParts d).sLL.2.length ≤ S.program.length := by
    have h1 := Record.sl_sLL_le hI d
    show _ ≤ r'.program.length
    rw [hmore, List.length_append]; omega
  have hwne : ∀ y ∈ (r.slTu₀ d).contour, S.program.word y.1 ≠ [] := fun y hy =>
    hI'.wordsNonempty y.1 (lt_of_lt_of_le (RTree.contour_below _ hTu y hy) hlenS)
  have hTT : S.WellTyped K := hWF.typed
  have hcovT : Record.Covered Cat K S := hWF.covered
  have hExp : Record.ExpOK Cat K S := ⟨hWL _, hOW _, hTT, hcovT⟩
  have hsome : ∀ j, j < S.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag S.program) K S j = some x :=
    fun j hj => by
      obtain ⟨src, tgt, hl, -⟩ := hTT j hj
      exact ⟨_, hExp.plusAt hl⟩
  -- the program of the box
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hle₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m, hm⟩ := hE₀₂.program
    rw [hm]; simp [Record.slRf₀]
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm₂, Dt₂, _, _, e₂, st₂, ds₂, c₂, y₂, k₂, hSl, -⟩ := slAt_of_holds D hH hA hcase
  obtain ⟨hTb0, hcont, hcl0, hkt, hmine⟩ := hSl.tu₀_facts
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit⟩ := hSl.leaf_box laws hBF hN
  have hnodes₂ : ∀ y ∈ (r.slTu₀ d).contour, y.1 < (r.slRf₂ ops d).1.program.length := fun y hy => by
    have := hcont y hy; omega
  -- the normal forms
  have hx := Record.sl_pre_x hI d
  have hBx : Backward (r.sbParts d).sLL.2 := (Record.sb_sLL_spec hI d).2.1
  obtain ⟨mb, hmb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
  have hny : r.slProgram d = (r.slParts d).nx.2.1.1 ++ mb := by
    show (r.slParts d).ny.2.1.1 = _
    rw [Record.slParts_ny, hmb]
  have hnxlen : (r.slParts d).nx.2.1.1.length ≤ (r.slProgram d).length := by
    rw [hny, List.length_append]; omega
  have hsLLnx : (r.sbParts d).sLL.2.length ≤ (r.slParts d).nx.2.1.1.length := by
    obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTx d)
      ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    rw [Record.slParts_nx, hb]; simp
  cases hl : (r.slLeafTree d).isEmptyEquality
  · -- the box regrouped along the contour of the closed tree
    obtain ⟨hne, hnd0, hcl, hk, hmine', hext, -, hcol, hok, hwL, -, -, -, hcov⟩ :=
      slLeafBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N hH hA hfs
        hRS hop hH' hcov' hN hTT hcovT hl
    have hsh : TreeCatShape S.program (r.slLeafTree d) :=
      treeCatShape_of_nodeShape _ (Record.slLeafTree_readoutsNodeShape hI hRS hNS d ⟨more, hmore⟩)
    obtain ⟨⟨ta, hta⟩, -⟩ := coarseBox_items_sim ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
      (r.slStubs d) (r.slRf₂ ops d).1 hne hnd0 hcl hk hmine' hext hTT hsome hcol hok hwL hF hBk
      (n₀ := 0) (Nat.zero_le _) hwne
    obtain ⟨xE, hxE⟩ := hsome _ (Record.exprLegs_lt hta)
    have hX : Record.ExpAt Cat K S
        (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1).2.node xE ta := ⟨hxE, hta⟩
    have e := nodeTagged_of_expAt hX
    rw [slCoarse_eq ops scale r d N hl, e] at hB hB' ⊢
    -- a node written after the normal form of the leaf
    have hlate : ∀ (ws : WordProgram), (r.slLeafTree d).NodesBelow ws.length → ws.length ≤ q →
        ∀ l, (r.slLeafTree d).items = some l → ∀ w ∈ Cat.ports S.program (dualItems l),
          portOccs (Cat.plusProgram S.program) (Cat.flatAddr S.program q) w = [] := by
      intro ws hbelow hwq l hl'
      refine (ports_free_of_lt hF hBk hq l fun it hit => ?_).2
      obtain ⟨i, b, rfl⟩ := RTree.items_allNodes _ l hl' it hit
      have := SymPlGH.Paper.Section14Composite.rtree_items_inProgram (ws := ws) _ hbelow l hl' _ hit
      simp only [Item.InProgram] at this
      exact ⟨i, b, rfl, by omega⟩
    cases hs : r.graph.slSide d
    · -- the leaf at `x`: its normal form is the first
      set s₀ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hs₀
      have hLT : r.slLeafTree d = ((r.slTx d).norm s₀).1 := by
        unfold Record.slLeafTree; rw [if_neg (by simp [hs]), Record.slParts_nx]
      obtain ⟨-, hbelow, -⟩ := RTree.norm_spec shadedKit₀ false (r.slTx d) s₀ hBx hx.1 hx.2.1 hx.2.2
      have hnxS : ∃ more', S.program = ((r.slTx d).norm s₀).2.1.1 ++ more' :=
        ⟨mb ++ more, by
          show r'.program = _
          rw [hmore, hny, List.append_assoc]; rfl⟩
      by_cases hlt : q < (r.slParts d).nx.2.1.1.length
      · -- a node of the normal form of the leaf
        have hqr : q < (r.slRf₂ ops d).1.program.length := by omega
        have hsite : TreeQSite Cat S.program q (r.slLeafTree d) := by
          rw [hLT]
          exact (norm_sites hF hBk shadedKit₀ false hq (r.slTx d) s₀ s₀.1.length hBx hx.1 le_rfl hx.2.1 hx.2.2
            hnxS).2 hq0 hlt
        exact coarseBox_normNode_chain' ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
          (r.slStubs d) (r.slRf₂ ops d).1 hne hnd0 hcl hk hmine' hext hTT hsome hcol hok hwL hF hBk hcov hsh hq hQl
          hqr hqc hqs (fun l hl' L w R' kd L' w' R'' kd' e₁ h₁ e₂ h₂ =>
            (hcase_of_treeQSite hF hBk hq hQl' hwL hsite l hl' L w R' kd L' w' R'' kd' e₁ h₁ e₂ h₂).imp_right
              And.right) hX hB hB'
      · -- a node after the normal form of the leaf
        have hbelow' : (r.slLeafTree d).NodesBelow (r.slParts d).nx.2.1.1.length := by
          rw [hLT]; exact hbelow
        exact coarseBox_lateNode_chain ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1 hne hnd0 hcl hk hmine' hext hTT hsome hcol hok hwL hF hBk hcov hsh hq hQl hqc hqs
          (hlate _ hbelow' (by omega)) hX hB hB'
    · -- the leaf at `y`: its normal form is the second
      set s₁ : WordProgram × ℕ := (r.slParts d).nx.2.1 with hs₁
      have hpy := Record.sl_pre_y hI d
      have hy0 := (Record.sl_pre_y₀ hI d).1
      have hBy : Backward s₁.1 := (Record.sl_norm_x hI d shadedKit₀ false).backward
      have hLT : r.slLeafTree d = ((r.slTy d).norm s₁).1 := by
        unfold Record.slLeafTree; rw [if_pos hs, Record.slParts_ny]
      obtain ⟨-, hbelow, -⟩ := RTree.norm_spec shadedKit₀ false (r.slTy d) s₁ hBy hpy.1 hpy.2.1 hpy.2.2
      have hnyS : ∃ more', S.program = ((r.slTy d).norm s₁).2.1.1 ++ more' := ⟨more, hmore⟩
      have hns := norm_sites hF hBk shadedKit₀ false hq (r.slTy d) s₁ (r.sbParts d).sLL.2.length hBy hy0 hsLLnx
        hpy.2.1 hpy.2.2 hnyS
      have hplen : ((r.slTy d).norm s₁).2.1.1.length = (r.slProgram d).length := rfl
      by_cases h₁ : q < (r.slParts d).nx.2.1.1.length
      · -- a node of the normal form of the hub
        have hfree : TreeQFree Cat S.program q (r.slLeafTree d) := by
          rw [hLT]; exact hns.1 hq0 h₁
        exact coarseBox_lateNode_chain ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1 hne hnd0 hcl hk hmine' hext hTT hsome hcol hok hwL hF hBk hcov hsh hq hQl hqc hqs
          (fun l hl' => dualPorts_free_of_treeQFree hfree hl') hX hB hB'
      by_cases h₂ : q < (r.slProgram d).length
      · -- a node of the normal form of the leaf
        have hqr : q < (r.slRf₂ ops d).1.program.length := by omega
        have hsite : TreeQSite Cat S.program q (r.slLeafTree d) := by
          rw [hLT]; exact hns.2 (by show (r.slParts d).nx.2.1.1.length ≤ q; omega) (by rw [hplen]; exact h₂)
        exact coarseBox_normNode_chain' ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
          (r.slStubs d) (r.slRf₂ ops d).1 hne hnd0 hcl hk hmine' hext hTT hsome hcol hok hwL hF hBk hcov hsh hq hQl
          hqr hqc hqs (fun l hl' L w R' kd L' w' R'' kd' e₁ h₁ e₂ h₂ =>
            (hcase_of_treeQSite hF hBk hq hQl' hwL hsite l hl' L w R' kd L' w' R'' kd' e₁ h₁ e₂ h₂).imp_right
              And.right) hX hB hB'
      · -- a node after the normal form of the leaf
        have hbelow' : (r.slLeafTree d).NodesBelow (r.slProgram d).length := by
          rw [hLT, ← hplen]; exact hbelow
        exact coarseBox_lateNode_chain ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1 hne hnd0 hcl hk hmine' hext hTT hsome hcol hok hwL hF hBk hcov hsh hq hQl hqc hqs
          (hlate _ hbelow' (by omega)) hX hB hB'
  · -- the box with no legs
    have hcs := hunit hl
    have hRprog : (r.slBoxR ops scale d N).1.Extends r' := Record.slBoxR_ext_out ops scale test hop hN
    have hrS : r'.Extends S := by
      obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
        ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
      exact ⟨⟨[], by show r'.program = r'.program ++ []; rw [List.append_nil]⟩, ⟨n₃, hn₃⟩⟩
    have hCext : (r.slCoarse ops scale d N).1.Extends S :=
      slExt_trans (slExt_trans (Record.slCoarse_ext_boxR ops scale r d N) hRprog) hrS
    have hext' : (unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1).1.Extends S := by
      have h := hCext; rw [slCoarse_eq_unit ops scale r d N hl] at h; exact h
    -- the width of the closed tree of the leaf
    have hle : (r.slProgram d).length ≤ S.program.length := by
      show _ ≤ r'.program.length; rw [hmore, List.length_append]; omega
    obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
    have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S.program := by
      intro u hu
      show u.ReadoutsSplit r'.program
      rw [hmore, hms, List.append_assoc]
      exact RTree.readoutsSplit_append _ (hRS u hu)
    have hRs₀ : (r.slTu₀ d).ReadoutsSplit S.program := by
      cases hs : r.graph.slSide d
      · rw [Record.slTu₀_side_false r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
      · rw [Record.slTu₀_side_true r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTy_readouts_mem d)
    have hw₀ : WidthOK Cat S.program (r.slTu₀ d) :=
      widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2)
    obtain ⟨xE, ta, hX, -⟩ := unitCoarse_facts (Cat := Cat) ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 hcs
      hnodes₂ hkt hmine hext' hTT hsome hw₀ (n₀ := 0) (Nat.zero_le _)
    have e := nodeTagged_of_expAt hX
    rw [slCoarse_eq_unit ops scale r d N hl, e] at hB hB' ⊢
    exact unitCoarse_node_chain ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 hcs hnodes₂ hkt hmine hext' hTT
      hsome hF hBk hq hQl hqs hX hB hB'

variable (D Cat K Kt letters decs PM ops test scale) in
set_option maxHeartbeats 1000000 in
/-- **The chains of the nodes from the cutoff of the normal forms on, through the box of the leaf** (the statement
`SLTreeBoxedChainsAt`; see the head of the file). -/
theorem slTreeBoxedChains_holds (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (htr : Cat.TransColour) (hFR : Cat.FlatReach) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters) :
    SLTreeBoxedChainsAt D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N hAt hNS hr π H q₀ hq₀ hq₀' B₀ B₀' h₁ h₂
  obtain ⟨hH, hA, hfs, hPG, hRS, hFCG, hop, hH', hcov', hN⟩ := hAt
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hcov : r.Covered Cat K :=
    Record.covered_shrink (r' := r.slGrow d) hCat hK hI.backward hI.exprsBelow ⟨m₀, hm₀⟩ rfl hPG.covered
  have hRprog : (r.slBoxR ops scale d N).1.Extends r' := Record.slBoxR_ext_out ops scale test hop hN
  have hc : Record.faceContent (r.slTreeBoxed ops scale r' d N) (r.slTreeRec ops r' d).faces.length =
      (r.slCoarse ops scale d N).2.node := by
    unfold Record.faceContent Record.slTreeBoxed; rw [Record.treeBoxed_getD_box]
  have htb : tbBox Cat K (r.slTreeRec ops r' d) (r.slTreeBoxed ops scale r' d N) =
      Record.nodeTagged Cat K (r.slTreeRec ops r' d) (r.slCoarse ops scale d N).2.node := by
    unfold tbBox; rw [hc, H.nodeTagged_eq]
  have eS : Record.nodeTagged Cat K (r.slTreeRec ops r' d) = Record.nodeTagged Cat K (r.slPreBox ops r' d) :=
    nodeTagged_congr rfl rfl
  refine H.newNodes_of_cases (n₀ := (r.sbParts d).sLL.2.length) (fun q hq0 hq' => .inl ⟨?_, fun B B' hB hB' => ?_⟩)
    q₀ hq₀ (by rw [H.prog]; exact hq₀') B₀ B₀' h₁ h₂
  · have hq : q < r'.program.length := by rw [H.prog] at hq'; exact hq'
    exact Record.slTreeBoxed_late_blocks ops scale hCat hNew hK hFR hF H hI hWE hcov hRprog hI'.backward hq0 hq
  · have hq : q < (r.slPreBox ops r' d).program.length := by rw [H.prog] at hq'; exact hq'
    rw [htb, eS] at hB hB' ⊢
    exact slLeafBox_box_chained laws hK hBF hCat hNew htr hF hWL hOW hSp x r r' d N hH hA hfs hPG hRS hNS hFCG hop
      hH' hcov' hN hq0 hq hB hB'

end Row

end SymPlGH.Paper.Section14Record
