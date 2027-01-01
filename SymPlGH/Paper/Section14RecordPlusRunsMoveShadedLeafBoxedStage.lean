module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxLinkInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent

/-!
# The runs of the shaded doubled leaf: the box keeps the runs, at a record of the run (Lemma
14.39(d))

At a record of the run where the shaded doubled leaf applies, the step from the record before the box to the record
after it keeps the runs of the diagram (the statement `SLBoxStage`, `slBoxStage_holds`) along the five links of the row
(`Record.slBoxRec_plusRunInvW`):

* the closed tree of the leaf made one tree and put into the box (the statement `SLTreeBoxedStage`, with the target of
  the box as long as the map of the tree);
* the cups of `W` absorbed (`slUncups_holds`);
* the box regrouped along its output list (the statement `SLRegroupStage`);
* the fresh crossings re-noded (`Record.slRegrouped_runLink`);
* the expressions of the cups dropped (`Record.slRenoded_drop_run`).

In the final digon the move is read with the tip on the shore `R` (as in the statement `SLPreBoxRow`).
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

/-- **The closed tree of the leaf put into the box**, at a record of the run: the two links from the record before
the box to the record with the closed tree in the box, and the target of the box as long as the map of the tree. -/
def SLTreeBoxedStage : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    (r.graph.slFinal d = true → r.graph.slSide d = true) → PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit →
    r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    List.IsChain (Record.RunLink Cat K)
      [r.slPreBox ops r' d, r.slTreeRec ops r' d, r.slTreeBoxed ops scale r' d N] ∧
    (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d)

/-- **The box regrouped along its output list**, at a record of the run. -/
def SLRegroupStage : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    (r.graph.slFinal d = true → r.graph.slSide d = true) →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d) →
    Record.RunLink Cat K (r.slUncupped ops scale r' d N) (r.slRegrouped ops scale r' d N)

/-- **The box keeps the runs of the diagram, at a record of the run** (see the head of the file). -/
theorem slBoxStage_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hTB : SLTreeBoxedStage D Cat K Kt letters decs PM ops test scale)
    (hRG : SLRegroupStage D Cat K Kt letters decs PM ops test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hr : PlusRunInvW Cat K (r.slPreBox ops r' d)) : PlusRunInvW Cat K (r.slBoxRec ops scale r' d N) := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  have hW := hWE.W_lt
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  obtain ⟨hT, htgt⟩ := hTB x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN
  -- the program of the record after the move
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  obtain ⟨-, -, -, ⟨mLL, hmLL⟩⟩ := Record.sb_sLL_spec hI d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more :=
    ⟨mLL ++ mh ++ mp ++ m₂, by
      rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh, hmLL]; simp⟩
  -- the keys
  have hpk := Record.slTreeRec_perm ops r r' d treeAdd_keys hidx hdarts hE
  have hkeys' : ((r.slTreeRec ops r' d).trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  have hfk : ∀ j, j < (r.slTu₀ d).ritems.length →
      r.slBoxKf ops r' d j ∉ (r.slTreeRec ops r' d).trees.flatMap RTree.keys := by
    intro j _ hm
    have h1 := Record.slPreBox_key_lt ops r r' d (hpk.mem_iff.mp hm)
    have h2 := Record.slFreshKey_ge ops r r' d j
    omega
  have hold : ∀ it ∈ (r.slPreBox ops r' d).allItems, it.key ∉ (r.slBoxPs ops scale r' d N).map Prod.fst :=
    fun it hit hm => by
      have h1 := Record.slPreBox_item_lt ops r r' d hit
      have h2 := Record.slBoxPs_key_ge ops scale r r' d N hm
      omega
  have hfr : ∀ F ∈ (r.slPreBox ops r' d).faces, ∀ it ∈ Record.faceReading F,
      it.key ∉ (r.slBoxPs ops scale r' d N).map Prod.fst :=
    fun F hF it hit => hold it (List.mem_flatMap.mpr ⟨F, hF, (faceReading_mem_iff _ _).mp hit⟩)
  have hZk : ∀ y ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, y.key ∉ (r.slBoxPs ops scale r' d N).map Prod.fst := by
    intro y hy
    refine hold y (mem_allItems_of_faceReading (g := Section14Record.faceOf r (r.graph.L d)) ?_)
    rw [Record.slPreBox_reading_W ops r r' d hW]
    cases hs : r.graph.slSide d
    · rw [Record.slPreRead_blocks_x r d hs]
      rw [Record.slBoxCr_x r d hs] at hy
      simp only [List.mem_append] at hy ⊢
      rcases hy with ((h | h) | h | h)
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inl (.inl (.inl (.inl (.inr h))))
    · rw [Record.slPreRead_blocks_y r d hs]
      rw [Record.slBoxCr_y r d hs] at hy
      simp only [List.mem_append] at hy ⊢
      rcases hy with ((h | h) | h | h)
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inl (.inl (.inl (.inl (.inr h))))
  -- the links
  have hU := slUncups_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp x r r' d N
    hH hA hfs hPG hFCG hop hH' hcov' hidx hdarts hE hkeys hitems hslot htgt
  have hG := hRG x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN htgt
  have hC := Record.slRegrouped_runLink ops scale r r' d N (List.getElem?_eq_some_iff.mp hidx).1 hkeys' hfk hfr hZk
    (Record.slNV_prog ops scale test hop hN) hI'.backward hF (Record.slTreeRec_low ops scale hI d N r')
    (Record.slRegrouped_absent ops scale hCat hNew hK hI hWE (Record.slBoxR_ext_out ops scale test hop hN)
      hI'.exprBackward hcov' hRpL)
  have hD := Record.slRenoded_drop_run ops scale hCat hK htr test hI hWE hop hN hI' hcov'
  exact Record.slBoxRec_plusRunInvW ops scale r r' d N hT hU hG hC hD hr

/-- **The box keeps the runs of the diagram** (the statement `SLBoxStage`), from the closed tree put into the box and the
box regrouped. -/
theorem slBoxStage_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hTB : SLTreeBoxedStage D Cat K Kt letters decs PM ops test scale)
    (hRG : SLRegroupStage D Cat K Kt letters decs PM ops test scale) :
    SLBoxStage D Cat K Kt letters decs PM ops test scale :=
  fun x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN hr =>
    slBoxStage_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp hTB hRG
      x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN hr

end Stage

end SymPlGH.Paper.Section14Record
