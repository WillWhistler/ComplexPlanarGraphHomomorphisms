module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubBoxFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs

/-!
# The runs of the shaded doubled leaf: the facts of the box of the leaf regrouped along the contour of its closed
tree (Lemma 14.39(d))

At a record of the run where the shaded doubled leaf applies, with the tree of the leaf in normal form not the empty
equality tensor, the box of the leaf regrouped along the contour of the closed tree `tu₀` of the leaf, with its cups
(`Record.slCoarse`, a `coarseBox`), has the facts of the box of a closed tree at the record before the box
(`slLeafBox_coarse_inputs`): the contour is not empty and lies on the program, the keys of `tu₀` are distinct and its
removed crossings its own, the box extends to the record before the box, which is well typed and expands, and the tree
of the leaf in normal form is listed, covered, of the widths of its words, and has the map of `tu₀` with the removed
crossings taken away.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the box of the leaf regrouped along the contour of the closed tree of the leaf**, at a record of the
run with the tree of the leaf in normal form not the empty equality tensor (see the head of the file). -/
theorem slLeafBox_coarse_inputs (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hT : (r.slPreBox ops r' d).WellTyped K) (hcovP : Record.Covered Cat K (r.slPreBox ops r' d))
    (hne0 : (r.slLeafTree d).isEmptyEquality = false) :
    (r.slTu₀ d).clearStubs.contour ≠ [] ∧
      (∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slRf₂ ops d).1.program.length) ∧
      (∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slRf₂ ops d).1.program.length) ∧
      (r.slTu₀ d).keys.Nodup ∧
      (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross ∧
      (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
        (r.slRf₂ ops d).1).1.Extends (r.slPreBox ops r' d) ∧
      (∀ j, j < (r.slPreBox ops r' d).exprs.length → ∃ x, Record.plusAt Cat
        (Cat.legTag (r.slPreBox ops r' d).program) K (r.slPreBox ops r' d) j = some x) ∧
      (∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters) ∧
      TreeOK Cat (r.slPreBox ops r' d).program (Cat.side (K.wire N)) (r.slLeafTree d) ∧
      WidthOK Cat (r.slPreBox ops r' d).program (r.slLeafTree d) ∧
      WidthOK Cat (r.slPreBox ops r' d).program (r.slTu₀ d) ∧
      (mapTreeLen Cat (r.slPreBox ops r' d).program (r.slLeafTree d) =
          mapTreeLen Cat (r.slPreBox ops r' d).program (r.slTu₀ d).clearStubs ∧
        ∀ k, k < mapTreeLen Cat (r.slPreBox ops r' d).program (r.slTu₀ d).clearStubs →
          mapTreePart Cat (r.slPreBox ops r' d).program (r.slLeafTree d) k =
            mapTreePart Cat (r.slPreBox ops r' d).program (r.slTu₀ d).clearStubs k) ∧
      Backward (r.slPreBox ops r' d).program ∧
      Cat.TreeCovered (r.slPreBox ops r' d).program (Cat.side (K.wire N)) (r.slLeafTree d) := by
  have hI := hH.1
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha hcase
  obtain ⟨hTbelow, -, hsrc, -, -, -, -, hitw, hword, -⟩ := hAt.leaf_box laws hBF hN
  obtain ⟨hTb0, hcont, hcl0, hk, hmine⟩ := hAt.tu₀_facts
  set S := r.slPreBox ops r' d with hSdef
  have hSp : S.program = r'.program := rfl
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hBws : Backward (r.slProgram d) := (Record.sl_norm_y hI d shadedKit₀ false).backward
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hle₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m, hm⟩ := hE₀₂.program
    rw [hm]; simp [Record.slRf₀]
  -- the box extends to the record before the box
  have hcoarseEq := slCoarse_eq ops scale r d N hne0
  have hCext : (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
      (r.slRf₂ ops d).1).1.Extends r' := by
    have h := slExt_trans (Record.slCoarse_ext_boxR ops scale r d N) (Record.slBoxR_ext_out ops scale test hop hN)
    rw [hcoarseEq] at h; exact h
  have hrS : r'.Extends S := by
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
      ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
    exact ⟨⟨[], by rw [hSp, List.append_nil]⟩, ⟨n₃, hn₃⟩⟩
  have hRext : (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
      (r.slRf₂ ops d).1).1.Extends S := slExt_trans hCext hrS
  have hExp : Record.ExpOK Cat K S := ⟨hWL _, hOW _, hT, hcovP⟩
  -- the box of the leaf is a covered node of the record after the move
  have hstep : (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.exprs[
      (r.slRf₂ ops d).1.exprs.length + 1]? = some (.detached (r.slLeafTree d) N) :=
    pushExprs_getElem? _ [.fixed _ _ _, .detached (r.slLeafTree d) N, .scalar _ _, .apply _ _] 1 _ rfl
  have hE2 : (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.Extends r' :=
    slExt_trans (slExt_trans (slRegroup_ext _ _) (slCupChain_ext _ _ _)) hCext
  have hdet : ENode.detached (r.slLeafTree d) N ∈ r'.exprs := by
    obtain ⟨new, hnew⟩ := hE2.exprs
    rw [hnew]
    exact List.mem_append_left _ (List.mem_of_getElem? hstep)
  obtain ⟨m, hsm, -, -, -, hTC⟩ := hcov' _ hdet
  have hloc : K.detached (r.slLeafTree d) r'.program N = K.detached (r.slLeafTree d) (r.slProgram d) N := by
    rw [hmore]; exact hK _ _ more N hBws hTbelow
  rw [hloc, hsrc] at hsm
  simp only [List.cons.injEq, and_true] at hsm
  subst hsm
  have hcov : Cat.TreeCovered S.program (Cat.side (K.wire N)) (r.slLeafTree d) := hTC
  -- split readout leaves
  have hRs : (r.slLeafTree d).ReadoutsSplit S.program := Record.slLeafTree_readoutsSplit hI hR d ⟨more, hmore⟩
  have hle : (r.slProgram d).length ≤ S.program.length := by rw [hSp, hmore, List.length_append]; omega
  have hbL : (r.slLeafTree d).NodesBelow S.program.length := RTree.nodesBelow_le hle _ hTbelow
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S.program := by
    intro u hu
    rw [hSp, hmore, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hR u hu)
  have hRs₀ : (r.slTu₀ d).ReadoutsSplit S.program := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
    · rw [Record.slTu₀_side_true r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTy_readouts_mem d)
  -- the normal form keeps the map
  have hnorm : mapTreeLen Cat S.program (r.slLeafTree d) = mapTreeLen Cat S.program (r.slTu₀ d).clearStubs ∧
      ∀ k, k < mapTreeLen Cat S.program (r.slTu₀ d).clearStubs →
        mapTreePart Cat S.program (r.slLeafTree d) k = mapTreePart Cat S.program (r.slTu₀ d).clearStubs k := by
    obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    cases hs : r.graph.slSide d
    · have hpre := Record.sl_pre_x hI d
      have hLeaf : r.slLeafTree d = ((r.slTx d).norm ((r.sbParts d).sLL.2,
          2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).1 := by
        unfold Record.slLeafTree; rw [hs]; rfl
      rw [Record.slTu₀_side_false r d hs, hLeaf]
      refine mapTree_norm Cat S.program shadedKit₀ false (r.slTx d) _ (Record.sb_sLL_spec hI d).2.1 hpre.1
        hpre.2.1 hpre.2.2 ⟨b ++ more, ?_⟩
      rw [hSp, hmore, ← List.append_assoc]
      congr 1
    · have hpre := Record.sl_pre_y hI d
      have hLeaf : r.slLeafTree d = ((r.slTy d).norm (r.slParts d).nx.2.1).1 := by
        unfold Record.slLeafTree; rw [hs]; rfl
      rw [Record.slTu₀_side_true r d hs, hLeaf]
      refine mapTree_norm Cat S.program shadedKit₀ false (r.slTy d) _
        (Record.sl_norm_x hI d shadedKit₀ false).backward hpre.1 hpre.2.1 hpre.2.2 ⟨more, ?_⟩
      rw [hSp, hmore]
      rfl
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, hk, hmine, hRext, fun j hj => ?_,
    fun c => Cat.colourLetter_mem _ c, treeOK_of_covered _ _ hcov hRs,
    widthOK_of_split _ hbL (fun o ho => (hRs o ho).2),
    widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2),
    hnorm, hH'.1.backward, hcov⟩
  · intro hnil
    rw [hnil] at hword
    have hc := RTree.contour_ne_of_covered _ hcov
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hc
    have hmem : Item.node y.1 (!y.2) ∈ dualItems ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2) := by
      unfold dualItems
      exact List.mem_map.mpr ⟨Item.node y.1 y.2, List.mem_reverse.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩), rfl⟩
    have hne := (hitw _ hmem).2
    have hnil' : itemsWord (r.slProgram d) (dualItems ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2)) =
        [] := by
      rw [hword]; simp [itemsString, WordNode.dualWord]
    unfold itemsWord at hnil'
    exact hne (List.flatMap_eq_nil_iff.mp hnil' _ hmem)
  · have := hcont x hx; omega
  · have := hcl0 x hx; omega
  · obtain ⟨src, tgt, hl, -⟩ := hT j hj
    exact ⟨_, hExp.plusAt hl⟩

end Row

end SymPlGH.Paper.Section14Record
