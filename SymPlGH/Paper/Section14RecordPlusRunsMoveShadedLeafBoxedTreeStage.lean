module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedOfBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxUnit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxNames
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxInputs
public import SymPlGH.Paper.Section14RecordPlusReadoutNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedNewLettersLow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNodeShape

/-!
# The runs of the shaded doubled leaf: the closed tree of the leaf put into the box, at a record of the run (proof of
Lemma 14.23, Lemma 14.39(d), Lemma 14.22)

At a record of the run where the shaded doubled leaf applies, the closed tree `tu₀` of the leaf is made one tree
(`Record.slTreeRec`, a re-rooting that renames nothing) and put into the box (`Record.slTreeBoxed`). Both steps keep
the runs of the diagram (the statement `SLTreeBoxedStage`, `slTreeBoxedStage_holds`): the second is a tree put into a
box (`Record.treeBoxed_runLink_of_box`), with the facts of the box from the box regrouped along the contour of `tu₀`
(`coarseBox_treeBoxed_inputs`, or `unitCoarse_facts` when the tree of the leaf in normal form has no legs), the codes
of its markers from the two nodes that the box writes (`coarseBox_codes`, `unitCoarse_codes`) lying below no content of
a face (`Record.slTreeRec_below_sep`), and the nodes from the program handed to the normal forms on (`n₀ = |sLL|`).
No letter from `n₀` on occurs along the box (`Record.slTreeBoxed_newLetters`). The readout leaves of the tree of the
leaf have the shape of their nodes by the node shape of the readout leaves of the record
(`Record.slLeafTree_readoutsNodeShape`). The ports of the box read item by item (`SLBoxPortsAt`) and the chains of the
nodes from `n₀` on (`SLTreeBoxedChainsAt`) are the statements of the box at a record of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Stage

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- The premises of the box at a record of the run. -/
abbrev SLBoxAt (x : Input D) (r r' : Record) (d N : ℕ) : Prop :=
  Holds D K Kt letters decs PM x r ∧ Applies r .shadedLeaf d ∧
    (r.graph.slFinal d = true → r.graph.slSide d = true) ∧ PlusInv Cat K (r.slGrow d) ∧ r.ReadoutsSplit ∧
    FaceCover Cat K (r.slGrow d) ∧ shadedLeafOpAt ops test scale r d = some r' ∧
    Holds D K Kt letters decs PM x r' ∧ Record.Covered Cat K r' ∧
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N

/-- **The ports of the target of the box read item by item**, at a record of the run. -/
def SLBoxPortsAt : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), SLBoxAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    ∃ wp : ℕ → ℕ × Bool, Record.BoxPorts Cat (r.slTreeRec ops r' d) (r.slTu₀ d) wp (r.sbParts d).sLL.2.length ∧
      ∀ ta, (r.slTreeRec ops r' d).exprLegs K (r.slCoarse ops scale d N).2.node = some ([], ta) →
        boxPortList (r.slTu₀ d) wp = Cat.ports (r.slTreeRec ops r' d).program ta

/-- **The chains of the nodes from the program of the normal forms on**, at a record of the run. -/
def SLTreeBoxedChainsAt : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), SLBoxAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    r.ReadoutsNodeShape → PlusRunInvW Cat K (r.slTreeRec ops r' d) → ∀ π, Record.TreeBox Cat K (r.slTreeRec ops r' d)
      (r.slTreeBoxed ops scale r' d N) (r.slTu₀ d) (r.slBoxKf ops r' d) π →
    ∀ q, (r.sbParts d).sLL.2.length ≤ q → q < r'.program.length → ∀ B B',
      Record.WBlockAt Cat K (r.slTreeBoxed ops scale r' d N) q B →
      Record.WBlockAt Cat K (r.slTreeBoxed ops scale r' d N) q B' →
      Record.WChainLinked Cat K (r.slTreeBoxed ops scale r' d N) q B B'

/-- **The closed tree of the leaf put into the box keeps the runs, at a record of the run** (see the head of the
file). -/
theorem slTreeBoxedStage_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hla : Cat.LettersApart) (hFR : Cat.FlatReach)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hPorts : SLBoxPortsAt D Cat K Kt letters decs PM ops test scale)
    (hChains : SLTreeBoxedChainsAt D Cat K Kt letters decs PM ops test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    List.IsChain (Record.RunLink Cat K)
      [r.slPreBox ops r' d, r.slTreeRec ops r' d, r.slTreeBoxed ops scale r' d N] ∧
    (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d) := by
  have hAt : SLBoxAt D Cat K Kt letters decs PM ops test scale x r r' d N :=
    ⟨hH, hA, hfs, hPG, hRS, hFCG, hop, hH', hcov', hN⟩
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  set S := r.slPreBox ops r' d with hSd
  set S' := r.slTreeRec ops r' d with hS'd
  set c := (r.slCoarse ops scale d N).2.node with hcd
  -- the record with the closed tree as one tree
  have hRI := Record.slTreeRec_rerootItems ops r r' d hidx hdarts hE hkeys
  have hpk := Record.slTreeRec_perm ops r r' d treeAdd_keys hidx hdarts hE
  have hpc := Record.slTreeRec_perm ops r r' d treeAdd_crossT hidx hdarts hE
  have hpr := Record.slTreeRec_perm ops r r' d treeAdd_readouts hidx hdarts hE
  have hk' : (S'.trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp hidx).1
  have hi : S'.vertexTrees[r.slTuIdx d]? = some (r.slTuRoot d, r.slTu₀ d) := by
    show ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d)[r.slTuIdx d]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_self hlt]
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems S' ↔ (κ, p) ∈ Record.crossingItems S := by
    intro κ p
    unfold Record.crossingItems
    rw [flatMap_crossingsKN_T, flatMap_crossingsKN_T]
    exact (hpc.map _).mem_iff
  have hrd : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems S' ↔ (κ, p, d') ∈ Record.readoutItems S := by
    intro κ p d'
    exact hpr.mem_iff
  have hB0 : ∀ κ ∈ S.trees.flatMap RTree.keys, κ < S.sbKeyBound := fun κ hκ =>
    lt_foldr_max_succ _ κ (List.mem_append_left _ hκ)
  have hkf : ∀ j, S.sbKeyBound ≤ r.slBoxKf ops r' d j := fun j => by
    simp only [Record.slBoxKf, Record.slFreshKey, ← hSd]; omega
  have hTT : S'.WellTyped K := hWF.typed
  have hcovT : Record.Covered Cat K S' := hWF.covered
  have hExp : Record.ExpOK Cat K S' := ⟨hWL _, hOW _, hTT, hcovT⟩
  have hsome : ∀ j, j < S'.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag S'.program) K S' j = some x :=
    fun j hj => by
      obtain ⟨src, tgt, hl, -⟩ := hTT j hj
      exact ⟨_, hExp.plusAt hl⟩
  -- the programs
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hLLp : ∃ more, r'.program = (r.sbParts d).sLL.2 ++ more :=
    ⟨mh ++ mp ++ m₂, by rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh]; simp⟩
  have hn₀ : (r.sbParts d).sLL.2.length ≤ S'.program.length := by
    obtain ⟨m, hm⟩ := hLLp; show _ ≤ r'.program.length; rw [hm]; simp
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hRprog : (r.slBoxR ops scale d N).1.Extends r' := Record.slBoxR_ext_out ops scale test hop hN
  have hrS : r'.Extends S' := by
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
      ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
    exact ⟨⟨[], by show r'.program = r'.program ++ []; rw [List.append_nil]⟩, ⟨n₃, hn₃⟩⟩
  have hCext : (r.slCoarse ops scale d N).1.Extends S' :=
    slExt_trans (slExt_trans (Record.slCoarse_ext_boxR ops scale r d N) hRprog) hrS
  -- the facts of the closed tree of the leaf
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hSl, -⟩ := slAt_of_holds D hH hA hcase
  obtain ⟨hTb0, hcont, hcl0, hkt, hmine⟩ := hSl.tu₀_facts
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit⟩ := hSl.leaf_box laws hBF hN
  have hle₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m, hm⟩ := hE₀₂.program
    rw [hm]; simp [Record.slRf₀]
  have hnodes₂ : ∀ y ∈ (r.slTu₀ d).contour, y.1 < (r.slRf₂ ops d).1.program.length := fun y hy => by
    have := hcont y hy; omega
  have hle : (r.slProgram d).length ≤ S'.program.length := by
    show _ ≤ r'.program.length; rw [hmore, List.length_append]; omega
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S'.program := by
    intro u hu
    show u.ReadoutsSplit r'.program
    rw [hmore, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hRS u hu)
  have hRs₀ : (r.slTu₀ d).ReadoutsSplit S'.program := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
    · rw [Record.slTu₀_side_true r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTy_readouts_mem d)
  have hw₀ : WidthOK Cat S'.program (r.slTu₀ d) :=
    widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2)
  -- the facts of the box, and its codes
  have hboxc : (∃ (π : TPt → TPt) (ta : List Item),
      Tangle (Cat.plusProgram S'.program) (Record.nodeTagged Cat K S' c) 0 π ∧
      (runSrc (Cat.plusProgram S'.program) (Record.nodeTagged Cat K S' c) 0).length = 0 ∧
      (runTgt (Cat.plusProgram S'.program) (Record.nodeTagged Cat K S' c) 0).length =
        mapTreeLen Cat S'.program (r.slTu₀ d) ∧
      (∀ j, j < mapTreeLen Cat S'.program (r.slTu₀ d) → (match mapTreePart Cat S'.program (r.slTu₀ d) j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x)) ∧
      S'.exprLegs K c = some ([], ta) ∧
      itemsWord S'.program ta = mapTreeWord S'.program (r.slTu₀ d) ∧
      ∀ (R' : Record) (i' : ℕ) (kf' : ℕ → ℕ), R'.program = S'.program → R'.exprs = S'.exprs →
        ∀ (wp : ℕ → ℕ × Bool), Record.BoxPorts Cat R' (r.slTu₀ d) wp (r.sbParts d).sLL.2.length →
        (∀ j, j < (r.slTu₀ d).ritems.length → (Record.crossingInvs (R'.treeBoxed i' (r.slTu₀ d) kf' c)).lookup
          (kf' j) = some (!Record.sideDual R' (tItem (r.slTu₀ d) j).key (tItem (r.slTu₀ d) j).sideCode)) →
        (∀ j, j < (r.slTu₀ d).ritems.length → (tItem (r.slTu₀ d) j).node < R'.program.length) →
        boxPortList (r.slTu₀ d) wp = Cat.ports R'.program ta →
        (∀ q, (r.sbParts d).sLL.2.length ≤ q → q < R'.program.length → ∀ B B',
          Record.WBlockAt Cat K (R'.treeBoxed i' (r.slTu₀ d) kf' c) q B →
          Record.WBlockAt Cat K (R'.treeBoxed i' (r.slTu₀ d) kf' c) q B' →
          Record.WChainLinked Cat K (R'.treeBoxed i' (r.slTu₀ d) kf' c) q B B') →
        Record.TreeBox Cat K R' (R'.treeBoxed i' (r.slTu₀ d) kf' c) (r.slTu₀ d) kf' π →
        Record.TreeBoxBlocks Cat K R' (R'.treeBoxed i' (r.slTu₀ d) kf' c) (r.slTu₀ d) kf'
          (r.sbParts d).sLL.2.length) ∧
      (codesAt (Record.nodeTagged Cat K S' c) 0).Nodup ∧
      ∀ y ∈ codesAt (Record.nodeTagged Cat K S' c) 0,
        (legOfCode y).1 = (r.slRf₂ ops d).1.exprs.length ∨ (legOfCode y).1 = (r.slRf₂ ops d).1.exprs.length + 1 := by
    cases hl : (r.slLeafTree d).isEmptyEquality
    · obtain ⟨hne, -, hcl, -, -, hext, -, hcol, hok, hwL, -, hnorm, hBk, hcov⟩ :=
        slLeafBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N hH hA hfs
          hRS hop hH' hcov' hN hWF.typed hWF.covered hl
      have hns : (r.slLeafTree d).ReadoutsNodeShape S'.program := by
        show (r.slLeafTree d).ReadoutsNodeShape r'.program
        exact Record.slLeafTree_readoutsNodeShape hI hRS hNS d ⟨more, hmore⟩
      have hext' : (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1).1.Extends S' := ⟨hext.program, hext.exprs⟩
      have hcEq : c = (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1).2.node := by rw [hcd, slCoarse_eq ops scale r d N hl]
      rw [hcEq]
      refine ⟨coarseBox_treeBoxed_inputs ops scale _ _ _ N _ _ hne hnodes₂ hcl hkt hmine hext' hTT hsome hcol hok
        hwL hw₀ hnorm hF hBk hcov hns hn₀
        (Record.slBox_hM (Cat := Cat) (r' := r') ops scale hF Kt (r.graph.slSide d) test hI hI'.backward hop hN hl)
        (Record.slBox_hM' (Cat := Cat) (r' := r') ops scale hF Kt (r.graph.slSide d) test hI hI'.backward hop hN
          hl), ?_⟩
      exact coarseBox_codes ops scale _ _ _ N _ _ hne hnodes₂ hkt hmine hext' hTT hsome hcol hok hwL
    · have hcs := hunit hl
      have hcEq : c = (unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1).2.node := by
        rw [hcd, slCoarse_eq_unit ops scale r d N hl]
      have hext' : (unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1).1.Extends S' := by
        have h := hCext; rw [slCoarse_eq_unit ops scale r d N hl] at h; exact h
      rw [hcEq]
      obtain ⟨x₀, ta₀, hx, hs, hw, hFr, hRr, hG⟩ :=
        unitCoarse_facts ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 hcs hnodes₂ hkt hmine hext' hTT hsome hw₀
          hn₀
      refine ⟨treeBoxed_inputs_of_facts hn₀ hx hs hw hFr hRr hG, ?_⟩
      rw [unitCoarse_codes ops _ _ _ hnodes₂ hkt hmine hext' hTT hsome]
      exact ⟨List.nodup_nil, fun y hy => by simp at hy⟩
  obtain ⟨hbox, hcnd, hcS⟩ := hboxc
  have htgt : (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K S c) 0).length = mapTreeLen Cat r'.program (r.slTu₀ d) := by
    obtain ⟨-, -, -, -, h3, -⟩ := hbox
    have e : Record.nodeTagged Cat K S = Record.nodeTagged Cat K S' := nodeTagged_congr rfl rfl
    rw [e]; exact h3
  -- the codes against the faces
  have hsep := Record.slTreeRec_below_sep ops scale hI hWE hRprog hI'.exprBackward
  have hcbox : ∀ e e', e ∈ markers (Record.nodeTagged Cat K S' c) → e' ∈ markers (Record.nodeTagged Cat K S' c) →
      e.2.1 = e'.2.1 → e = e' := by
    intro e e' he he' hc
    rw [← markers_codes] at hcnd
    exact List.inj_on_of_nodup_map hcnd he he' hc
  have h4 := Record.slCoarse_four_le ops scale hRprog
  have hcdisj : ∀ f, f < S'.faces.length → ∀ e ∈ markers (Record.nodeTagged Cat K S' (Record.faceContent S' f)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K S' c), e.2.1 ≠ e'.2.1 := by
    intro f hf e he e' he' hc
    have h₁ := markers_code_reach_len htr hcovT _ e he
    have hm : e'.2.1 ∈ codesAt (Record.nodeTagged Cat K S' c) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he'
    have h₂ := hcS _ hm
    rw [← hc] at h₂
    rcases hsep f hf _ h₁ with h | h <;> rcases h₂ with h' | h' <;> omega
  -- the link of the box
  obtain ⟨wp, hP, hW⟩ := hPorts x r r' d N hAt
  have hread : ∀ f, f < S'.faces.length → ∀ it ∈ Record.faceReading (S'.faces.getD f ([], [], 0)),
      it.key ∈ (r.slTu₀ d).keys → ∃ it' ∈ (r.slTu₀ d).ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode :=
    fun f hf it hit hκ => Record.treeBoxed_read hi hk' (fun f hf it hit => by
        rcases hitems f hf it hit with ⟨b, hb, p, hp⟩ | ⟨hb, p, d', hp⟩
        · exact .inl ⟨b, hb, p, (hcr _ _).mpr hp⟩
        · exact .inr ⟨hb, p, d', (hrd _ _ _).mpr hp⟩) f hf it hit hκ
  have hinj : ∀ j j', j < (r.slTu₀ d).ritems.length → j' < (r.slTu₀ d).ritems.length →
      r.slBoxKf ops r' d j = r.slBoxKf ops r' d j' → j = j' :=
    fun j j' _ _ h => by simp only [Record.slBoxKf] at h; omega
  have hfk : ∀ j, j < (r.slTu₀ d).ritems.length → r.slBoxKf ops r' d j ∉ S'.trees.flatMap RTree.keys :=
    fun j _ hj => by
      have := hB0 _ (hpk.mem_iff.mp hj)
      have := hkf j; omega
  have hfr : ∀ j, j < (r.slTu₀ d).ritems.length → ∀ f, f < S'.faces.length →
      ∀ it ∈ Record.faceReading (S'.faces.getD f ([], [], 0)), it.key ≠ r.slBoxKf ops r' d j :=
    fun j _ f hf it hit he => by
      have h1 : it.key < S.sbKeyBound :=
        lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, mem_allItems_of_faceReading hit, rfl⟩))
      have := hkf j; omega
  obtain ⟨π, ta, htang, hsrc, htgt', hpair, hlm, hw, hBb⟩ := hbox
  have hlm' : (S'.treeBoxed (r.slTuIdx d) (r.slTu₀ d) (r.slBoxKf ops r' d) c).exprLegs K c = some ([], ta) := by
    rw [exprLegs_eq_of K (Record.treeBoxed_program (r := S') (i := r.slTuIdx d) (t := r.slTu₀ d)
      (kf := r.slBoxKf ops r' d) (c := c))
      (Record.treeBoxed_exprs (r := S') (i := r.slTuIdx d) (t := r.slTu₀ d) (kf := r.slBoxKf ops r' d) (c := c))]
    exact hlm
  -- the letters from the program of the normal forms on
  obtain ⟨mLL, hmLL⟩ := (Record.sb_sLL_spec hI d).2.2.2
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more := by
    obtain ⟨m, hm⟩ := hLLp; exact ⟨mLL ++ m, by rw [hm, hmLL, List.append_assoc]⟩
  have hnewL := Record.slTreeBoxed_newLetters ops scale hCat hNew hK hF hFR hI hWE hRprog hI'.exprBackward hcov' hRpL
    hI'.backward hidx hTT hsome hnodes₂ (fun y hy => by have := hcl0 y hy; omega) hkt hmine
    (n₀ := (r.sbParts d).sLL.2.length) le_rfl
  have hlink := Record.treeBoxed_runLink (Cat := Cat) (K := K) (c := c) hi hk' hslot hI'.backward hread hinj hfk hfr
    htang hsrc htgt' hpair hla htr hExp hlm' hw (fun p => Record.treeBoxed_itemNodes hi hk' p)
    (fun hr => Record.treeBoxed_codes hr.codes hcbox hcdisj) hn₀
    (fun hr H => hBb S' (r.slTuIdx d) (r.slBoxKf ops r' d) rfl rfl wp hP
      (fun j hj => Record.treeBoxed_lookup_fresh hi hinj hfk hj) (fun j hj => slotOK_ritems_lt _ hslot _ (tItem_mem hj))
      (hW ta hlm) (hChains x r r' d N hAt hNS hr π H) H) hnewL
  exact ⟨.cons_cons (Record.RunLink.reroot hRI) (.cons_cons hlink (.singleton _)), htgt⟩

/-- **The closed tree of the leaf put into the box keeps the runs** (the statement `SLTreeBoxedStage`). -/
theorem slTreeBoxedStage_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hla : Cat.LettersApart) (hFR : Cat.FlatReach)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hPorts : SLBoxPortsAt D Cat K Kt letters decs PM ops test scale)
    (hChains : SLTreeBoxedChainsAt D Cat K Kt letters decs PM ops test scale) :
    SLTreeBoxedStage D Cat K Kt letters decs PM ops test scale :=
  fun x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN =>
    slTreeBoxedStage_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW hla hFR laws hBF
      hPorts hChains x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN

end Stage

end SymPlGH.Paper.Section14Record
