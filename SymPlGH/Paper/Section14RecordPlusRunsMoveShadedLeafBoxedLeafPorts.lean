module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsUnit

/-!
# The runs of the shaded doubled leaf: the ports of the target of the box of the leaf (proof of Lemma 14.23, Step
'the wiring record' (d))

At a record of the run where the shaded doubled leaf applies, the box of the leaf regrouped along the contour of the
closed tree `tu₀` of the leaf, with its cups (`Record.slCoarse`), reads its target port by port as `tu₀` reads its
items, below the cutoff of the normal forms (`slLeafBox_ports`): in both forms of the box (`coarseBox_boxPorts`,
`unitCoarse_boxPorts`), with the passages of the crossings of `tu₀` those of the record with `tu₀` as one tree
(`Record.slTreeRec`). This is the statement `SLBoxPortsAt` (`slBoxPortsAt_holds`).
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

/-- **The closed tree of the leaf is a tree of the record with it as one tree**, whose keys are distinct. -/
theorem slTreeRec_tu₀_mem (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r') :
    r.slTu₀ d ∈ (r.slTreeRec ops r' d).trees ∧
      ((r.slTreeRec ops r' d).trees.flatMap RTree.keys).Nodup := by
  have hI := hH.1
  obtain ⟨hidx, hE, hkeys, -, -⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hR hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  have hpk := Record.slTreeRec_perm ops r r' d treeAdd_keys hidx hdarts hE
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp hidx).1
  have hi : (r.slTreeRec ops r' d).vertexTrees[r.slTuIdx d]? = some (r.slTuRoot d, r.slTu₀ d) := by
    show ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d)[r.slTuIdx d]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_self hlt]
  exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩), hpk.nodup_iff.mpr hkeys⟩

/-- **The box of the leaf reads its target port by port as the closed tree of the leaf reads its items** (see the
head of the file). -/
theorem slLeafBox_ports (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∃ wp : ℕ → ℕ × Bool, Record.BoxPorts Cat (r.slTreeRec ops r' d) (r.slTu₀ d) wp (r.sbParts d).sLL.2.length ∧
      ∀ ta, (r.slTreeRec ops r' d).exprLegs K (r.slCoarse ops scale d N).2.node = some ([], ta) →
        boxPortList (r.slTu₀ d) wp = Cat.ports (r.slTreeRec ops r' d).program ta := by
  have hI := hH.1
  set S' := r.slTreeRec ops r' d with hS'd
  obtain ⟨hmem, hk'⟩ := slTreeRec_tu₀_mem D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hlook := tree_lookup_of_mem hmem hk'
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  have hTT : S'.WellTyped K := hWF.typed
  have hcovT : Record.Covered Cat K S' := hWF.covered
  have hExp : Record.ExpOK Cat K S' := ⟨hWL _, hOW _, hTT, hcovT⟩
  have hsome : ∀ j, j < S'.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag S'.program) K S' j = some x :=
    fun j hj => by
      obtain ⟨src, tgt, hl, -⟩ := hTT j hj
      exact ⟨_, hExp.plusAt hl⟩
  -- the programs
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hle₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m, hm⟩ := hE₀₂.program
    rw [hm]; simp [Record.slRf₀]
  have hn₀ : (r.sbParts d).sLL.2.length ≤ (r.slRf₂ ops d).1.program.length :=
    le_trans (Record.sl_sLL_le hI d) hle₂
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hle : (r.slProgram d).length ≤ S'.program.length := by
    show _ ≤ r'.program.length; rw [hmore, List.length_append]; omega
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hSl, -⟩ := slAt_of_holds D hH hA hcase
  obtain ⟨-, hcont, -, hkt, hmine⟩ := hSl.tu₀_facts
  have hnodes₂ : ∀ y ∈ (r.slTu₀ d).contour, y.1 < (r.slRf₂ ops d).1.program.length := fun y hy => by
    have := hcont y hy; omega
  have hlt : ∀ y ∈ (r.slTu₀ d).contour, y.1 < S'.program.length := fun y hy => by
    have := hcont y hy; omega
  have hwne : ∀ y ∈ (r.slTu₀ d).contour, S'.program.word y.1 ≠ [] :=
    fun y hy => hH'.1.wordsNonempty y.1 (hlt y hy)
  cases hl : (r.slLeafTree d).isEmptyEquality
  · obtain ⟨hne, -, hcl, -, -, hext, -, hcol, hok, hwL, -, -, hBk, -⟩ :=
      slLeafBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N hH hA hfs
        hRS hop hH' hcov' hN hWF.typed hWF.covered hl
    have hext' : (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
        (r.slRf₂ ops d).1).1.Extends S' := ⟨hext.program, hext.exprs⟩
    rw [slCoarse_eq ops scale r d N hl]
    exact coarseBox_boxPorts ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
      (r.slRf₂ ops d).1 hne hnodes₂ hcl hkt hmine hext' hTT hsome hcol hok hwL hF hBk hn₀ hwne hlook hlt
  · obtain ⟨-, -, -, -, -, -, -, -, -, hunit⟩ := hSl.leaf_box laws hBF hN
    have hcs := hunit hl
    have hRprog : (r.slBoxR ops scale d N).1.Extends r' := Record.slBoxR_ext_out ops scale test hop hN
    have hrS : r'.Extends S' := by
      obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
        ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
      exact ⟨⟨[], by show r'.program = r'.program ++ []; rw [List.append_nil]⟩, ⟨n₃, hn₃⟩⟩
    have hCext : (r.slCoarse ops scale d N).1.Extends S' :=
      slExt_trans (slExt_trans (Record.slCoarse_ext_boxR ops scale r d N) hRprog) hrS
    have hext' : (unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1).1.Extends S' := by
      have h := hCext; rw [slCoarse_eq_unit ops scale r d N hl] at h; exact h
    rw [slCoarse_eq_unit ops scale r d N hl]
    exact unitCoarse_boxPorts ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 hcs hnodes₂ hkt hmine hext' hTT hsome
      hF hH'.1.backward hn₀ hwne hlook hlt

/-- **The ports of the target of the box read item by item, at a record of the run** (the statement
`SLBoxPortsAt`). -/
theorem slBoxPortsAt_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale) :
    SLBoxPortsAt D Cat K Kt letters decs PM ops test scale :=
  fun x r r' d N ⟨hH, hA, hfs, hPG, hRS, hFCG, hop, hH', hcov', hN⟩ =>
    slLeafBox_ports D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH hA
      hfs hPG hRS hFCG hop hH' hcov' hN

end Row

end SymPlGH.Paper.Section14Record
