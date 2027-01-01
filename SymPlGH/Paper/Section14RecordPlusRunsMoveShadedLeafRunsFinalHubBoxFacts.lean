module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxNames
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxUnit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleWidths

/-!
# The final digon: the facts of the box of the hub regrouped along the contour of its closed tree (proof of Lemma
14.23, Lemma 14.39(d))

A covered tree has a nonempty contour (`RTree.contour_ne_of_covered`) and, with its readout leaves split, its readout
leaves are listed and fit their nodes (`treeOK_of_covered`). At a record of the run in the final digon with the leaf
at `y`, the box of the hub regrouped along the contour of the closed tree `th₀` of the hub, with its cups, has the
facts of the box of a closed tree at the record with `th₀` as one tree (`slHubBox_coarse_inputs`): the contour is not
empty and lies on the program, the keys of `th₀` are distinct and its removed crossings its own, the box extends to the
record, which is well typed and expands, and the tree of the hub in normal form is listed, covered, of the widths of
its words, and has the map of `th₀` with the removed crossings taken away.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Covered trees -/

section Covered

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

mutual
/-- **A covered tree has a nonempty contour.** -/
theorem RTree.contour_ne_of_covered {s : Bool} : ∀ t : RTree, Cat.TreeCovered ws s t → t.contour ≠ []
  | .equality cs, h => RForest.contour_ne_of_covered cs h
  | .crossing _ _ _ _, _ => by simp [RTree.contour]
  | .readout _ _ _ _, _ => by simp [RTree.contour]
  | .corner _, h => h.elim

/-- A covered forest has a nonempty contour. -/
theorem RForest.contour_ne_of_covered {s : Bool} : ∀ cs : RForest, Cat.ForestCovered ws s cs → cs.contour ≠ []
  | .nil, h => h.elim
  | .cons t .nil, h => by
      have := RTree.contour_ne_of_covered t h
      simp only [RForest.contour, List.append_nil]; exact this
  | .cons t (.cons u rest), h => by
      have := RTree.contour_ne_of_covered t h.2.1
      simp only [RForest.contour]
      intro he; exact this (List.append_eq_nil_iff.mp he).1
end

/-- A covered readout on a split node is listed and fits its node. -/
theorem mapReadoutOK_of_covered (s : Bool) (k : ℕ) : ∀ (d p : ℕ), p < ws.length → ReadoutShape ws d p →
    Cat.ReadoutCovered ws s k d p → MapReadoutOK Cat ws s k d p
  | 0, p, hp, _, h => by
      rw [PlusCatalogue.readoutCovered_zero] at h
      refine ⟨?_, h.1⟩
      unfold PlusCatalogue.bLam
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_flatAddr ws p hp, h.2, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [Cat.wl_dual]
      simp [WordNode.dualWord]
  | d + 1, p, _, ⟨x, z, hs, hx, hz, _, hr⟩, h => by
      rw [PlusCatalogue.readoutCovered_succ] at h
      obtain ⟨x', z', hs', -, -, hc⟩ := h
      rw [hs] at hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨rfl, rfl⟩ := hs'
      exact ⟨x, z, hs, hx, mapReadoutOK_of_covered s k d z hz hr hc⟩

mutual
/-- **A covered tree with split readout leaves is listed.** -/
theorem treeOK_of_covered (s : Bool) : ∀ t : RTree, Cat.TreeCovered ws s t → t.ReadoutsSplit ws → TreeOK Cat ws s t
  | .equality cs, h, hs => forestOK_of_covered s cs h (fun o ho => hs o (by simpa [RTree.readoutLeaves] using ho))
  | .crossing _ _ _ c, h, hs => ⟨h.1, treeOK_of_covered s c h.2 (fun o ho => hs o (by simpa [RTree.readoutLeaves] using ho))⟩
  | .readout key k p d, h, hs => by
      obtain ⟨hp, hsh⟩ := hs (key, k, p, d) (by simp [RTree.readoutLeaves])
      exact mapReadoutOK_of_covered s k d p hp hsh h.2
  | .corner _, h, _ => h.elim

/-- A covered forest with split readout leaves is listed. -/
theorem forestOK_of_covered (s : Bool) : ∀ cs : RForest, Cat.ForestCovered ws s cs →
    (∀ o ∈ cs.readoutLeaves, o.2.2.1 < ws.length ∧ ReadoutShape ws o.2.2.2 o.2.2.1) → ForestOK Cat ws s cs
  | .nil, h, _ => h.elim
  | .cons t .nil, h, hs =>
      ⟨treeOK_of_covered s t h (fun o ho => hs o (by simp [RForest.readoutLeaves, ho])), trivial⟩
  | .cons t (.cons u rest), h, hs =>
      ⟨treeOK_of_covered s t h.2.1 (fun o ho => hs o (by simp [RForest.readoutLeaves, ho])),
        forestOK_of_covered s (.cons u rest) h.2.2 (fun o ho => hs o (by
          simp only [RForest.readoutLeaves, List.mem_append] at ho ⊢; tauto))⟩
end

end Covered

/-! ## The box of the hub -/

section Prog

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The program of the content with the closed tree of the leaf retired extends the program of the normal
forms.** -/
theorem Record.slRf₃_prog (r : Record) (d N : ℕ) :
    ∃ more, (r.slRf₃ ops scale d N).1.program = r.slProgram d ++ more := by
  obtain ⟨m₂, h₂⟩ := (slRotItems_extends ops ((r.slA d).map r.slItemFlag)
    (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d))).program
  obtain ⟨m₁, h₁⟩ := (slRotItems_extends ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)).program
  obtain ⟨m₃, h₃⟩ := slRetire_prog ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
    (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)
  refine ⟨m₁ ++ m₂ ++ m₃, ?_⟩
  show (slRetire ops scale _ _ _ _ _ _ _ _ (r.slRf₂ ops d)).1.program = _
  rw [h₃, show (r.slRf₂ ops d).1.program = _ from h₂, h₁]
  simp [Record.slRf₀, List.append_assoc]

end Prog

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the box of the hub regrouped along the contour of the closed tree of the hub**, at a record of the
run in the final digon with the leaf at `y` and the tree of the hub in normal form not the empty equality tensor (see
the head of the file). -/
theorem slHubBox_coarse_inputs (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N N' : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (hne0 : (r.slHubTree d).isEmptyEquality = false) :
    (r.slTh₀ d).clearStubs.contour ≠ [] ∧
      (∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slRf₃ ops scale d N).1.program.length) ∧
      (∀ x ∈ (r.slTh₀ d).clearStubs.contour, x.1 < (r.slRf₃ ops scale d N).1.program.length) ∧
      (r.slTh₀ d).keys.Nodup ∧
      (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTh₀ d).keys)) = (r.slTh₀ d).deadCross ∧
      (coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
        (r.slRf₃ ops scale d N).1).1.Extends (r.slHubRec ops scale r' d N) ∧
      (r.slHubRec ops scale r' d N).WellTyped K ∧
      (∀ j, j < (r.slHubRec ops scale r' d N).exprs.length → ∃ x, Record.plusAt Cat
        (Cat.legTag (r.slHubRec ops scale r' d N).program) K (r.slHubRec ops scale r' d N) j = some x) ∧
      (∀ c, Cat.colourLetter (Cat.side (K.wire N')) c ∈ Cat.letters) ∧
      TreeOK Cat (r.slHubRec ops scale r' d N).program (Cat.side (K.wire N')) (r.slHubTree d) ∧
      WidthOK Cat (r.slHubRec ops scale r' d N).program (r.slHubTree d) ∧
      WidthOK Cat (r.slHubRec ops scale r' d N).program (r.slTh₀ d) ∧
      (mapTreeLen Cat (r.slHubRec ops scale r' d N).program (r.slHubTree d) =
          mapTreeLen Cat (r.slHubRec ops scale r' d N).program (r.slTh₀ d).clearStubs ∧
        ∀ k, k < mapTreeLen Cat (r.slHubRec ops scale r' d N).program (r.slTh₀ d).clearStubs →
          mapTreePart Cat (r.slHubRec ops scale r' d N).program (r.slHubTree d) k =
            mapTreePart Cat (r.slHubRec ops scale r' d N).program (r.slTh₀ d).clearStubs k) ∧
      Backward (r.slHubRec ops scale r' d N).program ∧
      Cat.TreeCovered (r.slHubRec ops scale r' d N).program (Cat.side (K.wire N')) (r.slHubTree d) := by
  have hI := hH.1
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hTbelow, -, hsrc, -, -, -, -, hitw, hword, -⟩ := hAt.hub_box laws hBF hfin hside hN'
  obtain ⟨hTb0, hcont, hcl0, hk, hmine⟩ := hAt.th₀_facts hfin hside
  set S := r.slHubRec ops scale r' d N with hSdef
  have hSp : S.program = r'.program := rfl
  obtain ⟨m3, hm3⟩ := Record.slRf₃_prog ops scale r d N
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hBws : Backward (r.slProgram d) := (Record.sl_norm_y hI d shadedKit₀ false).backward
  -- the box extends to the record after the move
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨hX, -⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
    (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hSext : (r.slBoxH ops scale d N N').1.Extends r' := by
    obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hX
    exact ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  have hcoarseEq := slBoxH_eq ops scale r d N N' hne0
  have hCext : (coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
      (r.slRf₃ ops scale d N).1).1.Extends r' := by
    have h := hSext; rw [hcoarseEq] at h; exact h
  have hRext : (coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
      (r.slRf₃ ops scale d N).1).1.Extends S := by
    obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hCext
    exact ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩
  -- typing and expansions
  have hT : S.WellTyped K := wellTyped_congr_pe (r := r') rfl rfl hH'.1.typed
  have hExp : Record.ExpOK Cat K S := ⟨hWL _, hOW _, hT, hcov'⟩
  -- the box of the hub is a covered node of the record after the move
  have hstep : (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N' (r.slRf₃ ops scale d N).1).1.exprs[
      (r.slRf₃ ops scale d N).1.exprs.length + 1]? = some (.detached (r.slHubTree d) N') :=
    pushExprs_getElem? _ [.fixed _ _ _, .detached (r.slHubTree d) N', .scalar _ _, .apply _ _] 1 _ rfl
  have hE2 : (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N' (r.slRf₃ ops scale d N).1).1.Extends
      r' := slExt_trans (slExt_trans (slRegroup_ext _ _) (slCupChain_ext _ _ _)) hCext
  have hdet : ENode.detached (r.slHubTree d) N' ∈ r'.exprs := by
    obtain ⟨new, hnew⟩ := hE2.exprs
    rw [hnew]
    exact List.mem_append_left _ (List.mem_of_getElem? hstep)
  obtain ⟨m, hsm, -, -, -, hTC⟩ := hcov' _ hdet
  have hloc : K.detached (r.slHubTree d) r'.program N' = K.detached (r.slHubTree d) (r.slProgram d) N' := by
    rw [hmore]; exact hK _ _ more N' hBws hTbelow
  rw [hloc, hsrc] at hsm
  simp only [List.cons.injEq, and_true] at hsm
  subst hsm
  have hcov : Cat.TreeCovered S.program (Cat.side (K.wire N')) (r.slHubTree d) := hTC
  -- split readout leaves
  have hRs : (r.slHubTree d).ReadoutsSplit S.program := Record.slHubTree_readoutsSplit hI hR d ⟨more, hmore⟩
  have hle : (r.slProgram d).length ≤ S.program.length := by rw [hSp, hmore, List.length_append]; omega
  have hbH : (r.slHubTree d).NodesBelow S.program.length := RTree.nodesBelow_le hle _ hTbelow
  have hth : r.slTh₀ d = r.slTx d := Record.slTh₀_side_true r d hside hfin
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S.program := by
    intro u hu
    rw [hSp, hmore, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hR u hu)
  have hRs₀ : (r.slTh₀ d).ReadoutsSplit S.program := by
    rw [hth]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
  -- the normal form keeps the map
  have hnorm : mapTreeLen Cat S.program (r.slHubTree d) = mapTreeLen Cat S.program (r.slTh₀ d).clearStubs ∧
      ∀ k, k < mapTreeLen Cat S.program (r.slTh₀ d).clearStubs →
        mapTreePart Cat S.program (r.slHubTree d) k = mapTreePart Cat S.program (r.slTh₀ d).clearStubs k := by
    have hpre := Record.sl_pre_x hI d
    have hHub : r.slHubTree d = ((r.slTx d).norm ((r.sbParts d).sLL.2,
        2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).1 := by
      unfold Record.slHubTree; rw [if_pos hside, Record.slParts_nx]
    obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    rw [hth, hHub]
    refine mapTree_norm Cat S.program shadedKit₀ false (r.slTx d) _ (Record.sb_sLL_spec hI d).2.1 hpre.1 hpre.2.1
      hpre.2.2 ⟨b ++ more, ?_⟩
    rw [hSp, hmore, ← List.append_assoc]
    congr 1
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, hk, hmine, hRext, hT, fun j hj => ?_,
    fun c => Cat.colourLetter_mem _ c, treeOK_of_covered _ _ hcov hRs,
    widthOK_of_split _ hbH (fun o ho => (hRs o ho).2),
    widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2),
    hnorm, hH'.1.backward, hcov⟩
  · intro hnil
    rw [hnil] at hword
    have hc := RTree.contour_ne_of_covered _ hcov
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hc
    have hmem : Item.node y.1 (!y.2) ∈ dualItems ((r.slHubTree d).contour.map fun x => Item.node x.1 x.2) := by
      unfold dualItems
      exact List.mem_map.mpr ⟨Item.node y.1 y.2, List.mem_reverse.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩), rfl⟩
    have hne := (hitw _ hmem).2
    have hnil' : itemsWord (r.slProgram d) (dualItems ((r.slHubTree d).contour.map fun x => Item.node x.1 x.2)) = [] := by
      rw [hword]; simp [itemsString, WordNode.dualWord]
    unfold itemsWord at hnil'
    exact hne (List.flatMap_eq_nil_iff.mp hnil' _ hmem)
  · have := hcont x hx; rw [hm3, List.length_append]; omega
  · have := hcl0 x hx; rw [hm3, List.length_append]; omega
  · obtain ⟨src, tgt, hl, -⟩ := hT j hj
    exact ⟨_, hExp.plusAt hl⟩

end Row

end SymPlGH.Paper.Section14Record
