module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupTgt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupTgt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncuppedFacts
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The runs of the shaded doubled leaf: the box face of the record with the cups of `W` absorbed (proof of Lemma
14.23, Lemma 14.39(d))

At a record of the run where the shaded doubled leaf applies, the content of the box face of the record with the
cups of `W` absorbed is the box of the leaf regrouped along the contour of the closed tree `tu₀` of the leaf, with its
cups (`Record.slCoarse`). It has its expansion, and every occurrence in it of a node handed to the normal forms is
chained to one standing at its target (`slLeafBox_exp`): by the facts of the box of a closed tree (`coarseBox_facts`),
or of the box with no legs (`unitCoarse_facts`) when the tree of the leaf in normal form is the empty equality tensor.
So the content of the box face has its expansion (`slUncuppedBoxExp_holds`), the box reads its target port by port
and the ports carry the occurrences of its content (`slCoarsePorts_holds`, with `slLeafBox_ports`), and the target of
the content of the box face is as long as its reading, before and after the regrouping
(`slUncuppedTgtLen_holds`, from `slUncupped_tgtLen_holds` and `Record.slRegrouped_tgtLen`).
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

/-- **The content of the box face of the record with the cups absorbed** is the box of the leaf. -/
theorem Record.slUncupped_faceContent (r R : Record) (d N : ℕ) :
    Record.faceContent (r.slUncupped ops scale R d N) r.faces.length = (r.slCoarse ops scale d N).2.node := by
  have hUf : (r.slUncupped ops scale R d N).faces = ((r.slPreBox ops R d).faces.set
      (Section14Record.faceOf r (r.graph.L d))
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] := rfl
  unfold Record.faceContent
  rw [hUf, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [Record.slPreBox_faces_length])]
  simp [Record.slPreBox_faces_length]

/-- The record with the cups absorbed has one face more than the record of the run. -/
theorem Record.slUncupped_faces_length_eq (r R : Record) (d N : ℕ) :
    (r.slUncupped ops scale R d N).faces.length = r.faces.length + 1 := by
  show (((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d)) _) ++ [_]).length = _
  simp [Record.slPreBox_faces_length]

/-- **The box of the leaf has its expansion, and every occurrence in it of a node handed to the normal forms is
chained to one standing at its target** (see the head of the file). -/
theorem slLeafBox_exp (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hLS : Cat.LettersSpelled letters)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∃ (X : CExpr Pd.R.signature) (tX : List Item),
      Record.ExpAt Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node X tX ∧
      ∀ q, q < (r.sbParts d).sLL.2.length →
        FreshRepX Cat r'.program X (Cat.ports r'.program tX) (Cat.flatAddr r'.program q) := by
  have hI := hH.1
  have hI' := hH'.1
  set S := r.slPreBox ops r' d with hSd
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  have hTT : S.WellTyped K := hWF.typed
  have hcovT : Record.Covered Cat K S := hWF.covered
  have hExp : Record.ExpOK Cat K S := ⟨hWL _, hOW _, hTT, hcovT⟩
  have hsome : ∀ j, j < S.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag S.program) K S j = some x :=
    fun j hj => by
      obtain ⟨src, tgt, hl, -⟩ := hTT j hj
      exact ⟨_, hExp.plusAt hl⟩
  have hSp : S.program = r'.program := rfl
  -- the programs
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hle₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m, hm⟩ := hE₀₂.program
    rw [hm]; simp [Record.slRf₀]
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hle : (r.slProgram d).length ≤ S.program.length := by
    rw [hSp, hmore, List.length_append]; omega
  have hn₀ : (r.sbParts d).sLL.2.length ≤ S.program.length := le_trans (Record.sl_sLL_le hI d) hle
  have hQl : ∀ q, q < (r.sbParts d).sLL.2.length → 0 < Record.itemLen Cat S q := by
    intro q hq
    have hH'₀ := hH'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm₂, Dt₂, _, _, st₂, -, -, -, hon', -, -⟩ := hH'₀
    have hq' : q < S.program.length := by omega
    rw [itemLen_eq_qLen hq']
    exact Record.flatWord_pos hLS hon' hI'.wordsNonempty q hq'
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hSl, -⟩ := slAt_of_holds D hH hA hcase
  obtain ⟨hTb0, hcont, -, hkt, hmine⟩ := hSl.tu₀_facts
  have hnodes₂ : ∀ y ∈ (r.slTu₀ d).contour, y.1 < (r.slRf₂ ops d).1.program.length := fun y hy => by
    have := hcont y hy; omega
  cases hl : (r.slLeafTree d).isEmptyEquality
  · obtain ⟨hne, -, hcl, -, -, hext, -, hcol, hok, hwL, hw₀, hnorm, hBk, hcov⟩ :=
      slLeafBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N hH hA hfs
        hRS hop hH' hcov' hN hWF.typed hWF.covered hl
    have hns : (r.slLeafTree d).ReadoutsNodeShape S.program := by
      rw [hSp]; exact Record.slLeafTree_readoutsNodeShape hI hRS hNS d ⟨more, hmore⟩
    obtain ⟨X, tX, hX, -, -, -, hFr, -⟩ := coarseBox_facts ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
      (r.slStubs d) (r.slRf₂ ops d).1 hne hnodes₂ hcl hkt hmine hext hTT hsome hcol hok hwL hw₀ hnorm hF hBk hcov hns
      hn₀ (Record.slBox_hM (Cat := Cat) (r' := r') ops scale hF Kt (r.graph.slSide d) test hI hI'.backward hop
        hN hl)
    refine ⟨X, tX, ?_, fun q hq => hFr q hq (hQl q hq)⟩
    rw [slCoarse_eq ops scale r d N hl]; exact hX
  · obtain ⟨-, -, -, -, -, -, -, -, -, hunit⟩ := hSl.leaf_box laws hBF hN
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
    have hRs₀ : (r.slTu₀ d).ReadoutsSplit S.program := by
      obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
      have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S.program := by
        intro u hu
        rw [hSp, hmore, hms, List.append_assoc]
        exact RTree.readoutsSplit_append _ (hRS u hu)
      cases hs : r.graph.slSide d
      · rw [Record.slTu₀_side_false r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
      · rw [Record.slTu₀_side_true r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTy_readouts_mem d)
    have hw₀ : WidthOK Cat S.program (r.slTu₀ d) :=
      widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2)
    obtain ⟨X, tX, hX, -, -, hFr, -, -⟩ :=
      unitCoarse_facts ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 hcs hnodes₂ hkt hmine hext' hTT hsome hw₀ hn₀
    refine ⟨X, tX, ?_, fun q hq => hFr q hq (hQl q hq)⟩
    rw [slCoarse_eq_unit ops scale r d N hl]; exact hX

/-- **The content of the box face of the record with the cups absorbed has its expansion, and it is the tagged
content of the box face.** -/
theorem slUncupped_box (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hLS : Cat.LettersSpelled letters)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∃ (X : CExpr Pd.R.signature) (tX : List Item),
      Record.ExpAt Cat K (r.slUncupped ops scale r' d N) (r.slCoarse ops scale d N).2.node X tX ∧
      Record.tagF Cat K (r.slUncupped ops scale r' d N) r.faces.length = X ∧
      (r.slTreeRec ops r' d).exprLegs K (r.slCoarse ops scale d N).2.node = some ([], tX) ∧
      ∀ q, q < (r.sbParts d).sLL.2.length →
        FreshRepX Cat r'.program X (Cat.ports r'.program tX) (Cat.flatAddr r'.program q) := by
  obtain ⟨X, tX, hX, hFr⟩ := slLeafBox_exp D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws
    hBF hLS x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN
  have hXU : Record.ExpAt Cat K (r.slUncupped ops scale r' d N) (r.slCoarse ops scale d N).2.node X tX :=
    expAt_congr_pe rfl rfl hX
  refine ⟨X, tX, hXU, ?_, ?_, hFr⟩
  · show Record.nodeTagged Cat K _ (Record.faceContent _ _) = X
    rw [Record.slUncupped_faceContent K Kt letters ops scale r r' d N]
    exact nodeTagged_of_expAt hXU
  · rw [exprLegs_eq_of K (r := r.slPreBox ops r' d) (r' := r.slTreeRec ops r' d) rfl rfl]
    exact hX.2

end Row

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The content of the box face has its expansion** in the record with the cups absorbed (the statement
`SLUncuppedBoxExp`). -/
theorem slUncuppedBoxExp_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hLS : Cat.LettersSpelled letters) :
    SLUncuppedBoxExp D Cat K Kt letters decs PM ops test scale := by
  rintro x r r' d N ⟨hH, hA, hfs, hPG, hRS, hNS, hFCG, hop, hH', hcov', hN, -⟩
  obtain ⟨X, tX, hX, -⟩ := slUncupped_box D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws
    hBF hLS x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN
  exact ⟨X, tX, hX⟩

/-- **The ports of the target of the box carry the occurrences of its content** (the statement `SLCoarsePorts`). -/
theorem slCoarsePorts_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hLS : Cat.LettersSpelled letters) :
    SLCoarsePorts D Cat K Kt letters decs PM ops test scale := by
  rintro x r r' d N ⟨hH, hA, hfs, hPG, hRS, hNS, hFCG, hop, hH', hcov', hN, -⟩
  obtain ⟨X, tX, -, htag, hlg, hFr⟩ := slUncupped_box D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF
    hWL hOW laws hBF hLS x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN
  obtain ⟨wp, hP, hW⟩ := slLeafBox_ports D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws
    hBF x r r' d N hH hA hfs hPG hRS hFCG hop hH' hcov' hN
  refine ⟨r.slTreeRec ops r' d, wp, boxPortList (r.slTu₀ d) wp, rfl, hP, rfl, fun q hq => ?_⟩
  rw [htag, hW tX hlg]
  exact hFr q hq

/-- **The targets of the contents are as long as the readings**, before and after the regrouping (the statement
`SLUncuppedTgtLen`). -/
theorem slUncuppedTgtLen_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hLS : Cat.LettersSpelled letters) :
    SLUncuppedTgtLen D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N hAt
  have h1 := slUncupped_tgtLen_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp
    x r r' d N hAt
  refine ⟨h1, ?_⟩
  have hlt : r.faces.length < (r.slUncupped ops scale r' d N).faces.length := by
    rw [Record.slUncupped_faces_length_eq K Kt letters ops scale r r' d N]; omega
  by_cases hcs : r.slOutList d = []
  · rw [Record.slRegrouped_eq_of_nil ops scale r r' d N hcs]
    exact h1 _ hlt
  have hAt' := hAt
  obtain ⟨hH, hA, hfs, hPG, hRS, hNS, hFCG, hop, hH', hcov', hN, -⟩ := hAt'
  have hI := hH.1
  obtain ⟨X, tX, hX, -⟩ := slUncupped_box D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws
    hBF hLS x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN
  have hT := slUncuppedTyped_of D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW x r r' d N
    hAt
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
  exact Record.slRegrouped_tgtLen (Cat := Cat) ops scale hcs (hWL _) (hOW _) hT
    (Record.slUncupped_covered ops scale hI hcov' hRpL)
    (Record.slBoxR_ext_uncupped ops scale (Record.slBoxR_ext_out ops scale test hop hN)) hX (h1 _ hlt)

end Holds

end SymPlGH.Paper.Section14Record
