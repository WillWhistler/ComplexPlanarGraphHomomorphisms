module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleWidths
public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The runs of the shaded doubled leaf: the widths of the trees of the box (proof of Lemma 14.23, Lemma 14.22)

A readout leaf whose node is split (`ReadoutShape`) reads as many letters of the datum as its node
(`readoutLen_of_shape`, `widthOK_of_split`). A tree covered by the catalogue is well placed (`treeOK_of_covered_bw`) and has the widths
of its words (`widthOK_of_covered`). For the box of the leaf: the closed tree of the leaf in normal form is covered,
being the tree of the box of the record after the move (`Record.slLeafTree_covered`), the closed tree before its
normal form has the widths of its words (`Record.slTu₀_widthOK`), and the normal form keeps the pairing of the places
of its map (`Record.slBox_hnorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) {ws : WordProgram}

theorem readoutShape_of_covered (hB : Backward ws) (s : Bool) (k : ℕ) : ∀ (d p : ℕ), p < ws.length →
    Cat.ReadoutCovered ws s k d p → ReadoutShape ws d p
  | 0, _, _, _ => trivial
  | d + 1, p, hp, ⟨x, z, hs, hx, hw, hr⟩ => by
    have hz : z < ws.length := (readoutSplit_lt hB hs).2.2
    exact ⟨x, z, hs, hx, hz, hw, readoutShape_of_covered hB s k d z hz hr⟩

theorem mapReadoutOK_of_covered_bw (hB : Backward ws) (s : Bool) (k : ℕ) : ∀ (d p : ℕ), p < ws.length →
    Cat.ReadoutCovered ws s k d p → MapReadoutOK Cat ws s k d p
  | 0, p, hp, ⟨hro, hw⟩ => by
    refine ⟨?_, hro⟩
    rw [bLam_eq_flat Cat hp, hw]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e := Cat.wl_dual (Cat.readoutWire s k)
    rw [e, WordNode.dualWord, List.length_map, List.length_reverse]
  | d + 1, p, hp, ⟨x, z, hs, hx, _, hr⟩ => by
    have hz : z < ws.length := (readoutSplit_lt hB hs).2.2
    exact ⟨x, z, hs, hx, mapReadoutOK_of_covered_bw hB s k d z hz hr⟩

mutual
/-- **A tree covered by the catalogue is well placed.** -/
theorem treeOK_of_covered_bw (hB : Backward ws) (s : Bool) : ∀ t : RTree, Cat.TreeCovered ws s t → TreeOK Cat ws s t
  | .equality cs, h => forestOK_of_covered_bw hB s cs h
  | .crossing _ _ _ c, h => ⟨h.1, treeOK_of_covered_bw hB s c h.2⟩
  | .readout _ k p d, h => mapReadoutOK_of_covered_bw Cat hB s k d p h.1 h.2
  | .corner _, _ => trivial

theorem forestOK_of_covered_bw (hB : Backward ws) (s : Bool) : ∀ cs : RForest, Cat.ForestCovered ws s cs →
    ForestOK Cat ws s cs
  | .nil, _ => trivial
  | .cons t .nil, h => ⟨treeOK_of_covered_bw hB s t h, trivial⟩
  | .cons t (.cons u rest), h => ⟨treeOK_of_covered_bw hB s t h.2.1, forestOK_of_covered_bw hB s (.cons u rest) h.2.2⟩
end

mutual
/-- **A tree covered by the catalogue has the widths of its words.** -/
theorem widthOK_of_covered (hB : Backward ws) (s : Bool) : ∀ t : RTree, Cat.TreeCovered ws s t → WidthOK Cat ws t
  | .equality cs, h => widthOKF_of_covered hB s cs h
  | .crossing _ _ _ c, h => ⟨h.1, widthOK_of_covered hB s c h.2⟩
  | .readout _ k p d, h => ⟨h.1, readoutLen_of_shape (Cat := Cat) d p h.1 (readoutShape_of_covered Cat hB s k d p h.1 h.2)⟩
  | .corner _, _ => trivial

theorem widthOKF_of_covered (hB : Backward ws) (s : Bool) : ∀ cs : RForest, Cat.ForestCovered ws s cs →
    WidthOKF Cat ws cs
  | .nil, _ => trivial
  | .cons t .nil, h => ⟨widthOK_of_covered hB s t h, trivial⟩
  | .cons t (.cons u rest), h => ⟨widthOK_of_covered hB s t h.2.1, widthOKF_of_covered hB s (.cons u rest) h.2.2⟩
end

end Generic

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- The record after the move extends the box of the leaf, for a closed tree of the leaf with legs. -/
theorem slBoxStep_ext_out (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hu : (r.slLeafTree d).isEmptyEquality = false) :
    (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.Extends r' := by
  have e : slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 =
      slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 := by
    unfold slBoxOf; rw [if_neg (by simp [hu])]
  have hB : r.slBoxR ops scale d N = slRegroupOut (r.slV d) (some (r.slCfine d)) (slCupChain
      (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
      (slRegroup (r.slTu₀ d).clearStubs.contour.reverse (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N
        (r.slRf₂ ops d).1))) := by unfold slBoxR; rw [e]
  have h1 := slExt_trans (slRegroup_ext (r.slTu₀ d).clearStubs.contour.reverse
    (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1))
    (slExt_trans (slCupChain_ext (r.slRf₂ ops d).1.program
      (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d)) _)
      (slRegroupOut_ext (r.slV d) (some (r.slCfine d)) _))
  rw [← hB] at h1
  exact slExt_trans h1 (slBoxR_ext_out ops scale test hop hN)

/-- **The closed tree of the leaf in normal form is covered by the catalogue**, as the tree of the box of the record
after the move. -/
theorem slLeafTree_covered {Pd : PlusData} {Cat : PlusCatalogue Pd}
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w])
    (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hu : (r.slLeafTree d).isEmptyEquality = false) (hcov : Record.Covered Cat K r') :
    Cat.TreeCovered r'.program (Cat.side (K.wire N)) (r.slLeafTree d) := by
  obtain ⟨-, ⟨n, hn⟩⟩ := slBoxStep_ext_out ops scale test hop hN hu
  have hm : ENode.detached (r.slLeafTree d) N ∈ r'.exprs := by
    rw [hn]
    refine List.mem_append_left _ ?_
    simp [slBoxStep, Record.pushExprs_eq_with']
  obtain ⟨m, hsrc, -, -, -, htc⟩ := hcov _ hm
  rw [hdet] at hsrc
  injection hsrc with h
  rw [h]; exact htc

/-- **The closed tree of the leaf before its normal form has the widths of its words** on every program extending the
program of the normal forms, when the readout leaves of the record are split. -/
theorem slTu₀_widthOK {Pd : PlusData} (Cat : PlusCatalogue Pd) {r : Record} (hI : RunInv K r) (hR : r.ReadoutsSplit)
    (d : ℕ) {ws : WordProgram} (hws : ∃ more, ws = r.slProgram d ++ more) : WidthOK Cat ws (r.slTu₀ d) := by
  obtain ⟨more, rfl⟩ := hws
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hb : (r.slTu₀ d).NodesBelow (r.slProgram d ++ more).length := by
    refine RTree.nodesBelow_le (show (r.slProgram d).length ≤ (r.slProgram d ++ more).length by simp) _ ?_
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact Record.sl_slTx_below hI d
    · rw [Record.slTu₀_side_true r d hs]; exact Record.sl_slTy_below hI d
  have hsp : (r.slTu₀ d).ReadoutsSplit (r.slProgram d ++ more) := by
    rw [hm₀, List.append_assoc]
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]
      exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append (m₀ ++ more) (hR u hu))
        (r.slTx_readouts_mem d)
    · rw [Record.slTu₀_side_true r d hs]
      exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append (m₀ ++ more) (hR u hu))
        (r.slTy_readouts_mem d)
  exact widthOK_of_split (Cat := Cat) _ hb fun o ho => (hsp o ho).2

/-- **The normal form of the closed tree of the leaf keeps the pairing of the places of its map**, on every program
extending the program of the normal forms. -/
theorem slBox_hnorm {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt' : OpenKit) (sd : Bool) {r : Record}
    (hI : RunInv K r) (d : ℕ) {ws : WordProgram} (hws : ∃ more, ws = r.slProgram d ++ more) :
    mapTreeLen Cat ws (r.slLeafTree d) = mapTreeLen Cat ws (r.slTu₀ d).clearStubs ∧
      ∀ k, k < mapTreeLen Cat ws (r.slTu₀ d).clearStubs →
        mapTreePart Cat ws (r.slLeafTree d) k = mapTreePart Cat ws (r.slTu₀ d).clearStubs k := by
  obtain ⟨s, hBs, hfine, hnorm, ⟨mP, hmP⟩, -⟩ := slLeaf_norm hI d
  obtain ⟨more, rfl⟩ := hws
  rw [← hnorm]
  exact mapTree_norm Cat _ Kt' sd (r.slTu₀ d) s hBs hfine.1 hfine.2.1 hfine.2.2
    ⟨mP ++ more, by rw [hmP, List.append_assoc]⟩

end Record

end SymPlGH.Paper.Section14Record
