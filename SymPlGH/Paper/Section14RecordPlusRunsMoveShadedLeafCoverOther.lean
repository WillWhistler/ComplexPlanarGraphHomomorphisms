module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPost
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys
public import SymPlGH.Paper.Section14RecordNormRecStubsKept

/-!
# The faces other than `W` after the shaded doubled leaf are covered (proof of Lemma 14.23)

The removals of the two normal forms are crossings of the trees before them, so their keys lie below the first fresh
key; read by no face other than `W` (`Record.sl_preFaces_stubsUnread`). Along the two normal forms the record before
them keeps the cover of its faces (`faceCover_foldD`); its faces after the steps are the faces of the record after the
move other than `W`, with the same contents, and their sides are sides of the trees after the move, since the closed
tree of the leaf shares no key with them. So the faces other than `W` after the move are covered
(`shadedLeafOpAt_otherCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {d : ℕ}

/-- **The removals of the normal forms are read by no face other than `W`**, their keys lying below the first fresh
key, when no item of these faces has the key of a removed crossing. -/
theorem sl_preFaces_stubsUnread (hI : RunInv K r) (h : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hfree : ∀ g ∈ r.slPreFaces d, ∀ its ∈ g.2.1, ∀ it ∈ its,
      it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst) :
    StubsUnread (r.slStepsT d) (r.sbS₀ d).2 (r.slPreFaces d) := by
  intro key p inv hx
  have hm : (key, p, inv) ∈ NormStep.stubs (r.slParts d).steps := by
    rw [← Record.slStepsT_step]
    exact List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨TStep.stub key p inv, hx, rfl⟩, rfl⟩
  have hkey : key ∈ (NormStep.stubs (r.slParts d).steps).map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
  refine ⟨?_, fun g hg its hits it hit e' => hfree g hg its hits it hit (e' ▸ hkey)⟩
  have hlt := (Record.slPre_keys hI h hcnt).2
  have hm' : (key, p, inv) ∈ r.slStubs d := hm
  rw [sl_stubs_eq] at hm'
  rcases List.mem_append.mp hm' with hm' | hm'
  · exact hlt key (List.mem_flatMap.mpr ⟨r.slTx d, slTx_mem_pre h,
      RTree.mem_deadCross_keys (List.mem_map_of_mem (f := Prod.fst) hm')⟩)
  · exact hlt key (List.mem_flatMap.mpr ⟨r.slTy d, slTy_mem_pre h,
      RTree.mem_deadCross_keys (List.mem_map_of_mem (f := Prod.fst) hm')⟩)

end Record

section Other

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The faces other than `W` after the shaded doubled leaf are covered**, away from the final digon, when the record
before the move with the program after it covers its faces and the faces other than `W`, re-rooted, are runs of the
contour of the trees before the normal forms that read no removed crossing. -/
theorem shadedLeafOpAt_otherCover {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = false) (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hFC : FaceCover Cat K ({ r with program := r'.program } : Record))
    (hpc : PiecesOK (treesState (r.slPreTrees d) (r.sbS₀ d)).cits (r.slPreFaces d))
    (hfree : ∀ g ∈ r.slPreFaces d, ∀ its ∈ g.2.1, ∀ it ∈ its,
      it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst)
    (hI' : RunInv K r') :
    ∀ f < r'.faces.length, f ≠ faceOf r (r.graph.L d) → FaceCoverAt (Cat := Cat) (K := K) r' f := by
  obtain ⟨⟨mws, hmws, -⟩, new, hnew, -⟩ := shadedLeafOp_grows ops test scale h
  obtain ⟨N, -, -, -, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
  set R : Record := { r with program := r'.program } with hR
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hgrow : Record.ProgGrow r R :=
    ⟨⟨m₀ ++ mws, by show r'.program = _; rw [hmws, hm₀, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r R := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hRB : Backward R.program := hI'.backward
  have hle : r.program.length ≤ (treesState (r.slPreTrees d) (r.sbS₀ d)).ws.length := by
    obtain ⟨⟨mp, hmp⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
    show r.program.length ≤ (r.sbParts d).sLL.2.length
    rw [hmp, List.length_append]; omega
  have hI₀ := Record.slW₀_stepInv hI d hS hcnt ⟨mws, hmws⟩ hCat hNew hK hF hcov hRB
  have hu := Record.sl_preFaces_stubsUnread hI hS hcnt hfree
  have hP₀ : FaceCover Cat K (R.withState (treesState (r.slPreTrees d) (r.sbS₀ d)) (r.slPreFaces d)) :=
    slW₀_cover hI hS hcnt hFC
  obtain ⟨σ', hEq, hInv', hcovW⟩ := faceCover_foldD E hF hRB (r.slStepsT d) _ _ (r.slPreFaces d)
    (Record.sl_runD hI hS hcnt) ⟨mws, hmws⟩ hI₀ hle hpc hu hP₀
  set W₁ := R.withState σ' (facesAfter ((r.slStepsT d).map TStep.step) (r.slPreFaces d)) with hW₁
  -- the extensions of the record before the move
  have hext' : r.Extends r' := ⟨⟨m₀ ++ mws, by rw [hmws, hm₀, List.append_assoc]⟩, ⟨new, hnew⟩⟩
  have hextW : r.Extends W₁ := ⟨⟨m₀ ++ mws, by show r'.program = _; rw [hmws, hm₀, List.append_assoc]⟩,
    ⟨[], by show r.exprs = _; simp⟩⟩
  have hon := itemsOn_of_wellTyped hI.typed
  intro f hf' hne
  have hfr : f < r.faces.length := by rw [hfa, List.length_mapIdx] at hf'; exact hf'
  have hmem : f ∈ r.slOtherIdx d := List.mem_filter.mpr ⟨List.mem_range.mpr hfr, by simpa using hne⟩
  obtain ⟨j, hj, hjf⟩ := List.getElem_of_mem hmem
  have hjL : j < (r.slPreFaces d).length := by rw [Record.slPreFaces_length]; exact hj
  have hjW : j < W₁.faces.length := by
    show j < (facesAfter _ (r.slPreFaces d)).length
    unfold facesAfter; rw [List.length_map]; exact hjL
  have hWj : W₁.faces.getD j ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1,
        ((r.faces.getD f ([], [], 0)).2.1.map (List.map (r.slRR d))).map
          (NormStep.applyAll ((r.slStepsT d).map TStep.step)),
        (r.faces.getD f ([], [], 0)).2.2) := by
    show (facesAfter _ (r.slPreFaces d)).getD j ([], [], 0) = _
    unfold facesAfter
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjL), List.getElem_map,
      ← List.getD_eq_getElem _ ([], [], 0) hjL, Record.slPreFaces_getD r d hj, hjf]
  have hr'f : r'.faces.getD f ([], [], 0) = r.slFi d (r.faces.getD f ([], [], 0)) := by
    rw [hfa, List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hfr), List.getElem_mapIdx, if_neg hne,
      List.getD_eq_getElem _ _ hfr]
  have hc : (r.faces.getD f ([], [], 0)).2.2 < r.exprs.length := Record.ProgGrow.content_lt hI.growInv hgrow hfr
  have hcW : Record.faceContent W₁ j = (r.faces.getD f ([], [], 0)).2.2 := by
    unfold Record.faceContent; rw [hWj]
  have hcr : Record.faceContent r' f = (r.faces.getD f ([], [], 0)).2.2 := by
    unfold Record.faceContent; rw [hr'f]; rfl
  refine faceCoverAt_ofFace (r := W₁) (r' := r') rfl hf' hjW ?_ ?_ ?_ ?_ hcovW
  · rw [hr'f, hWj, Record.slStepsT_step, List.map_map]
    rfl
  · rw [hcW, hcr, nodeTagged_extend hCat hK hI hcov hext' hc, nodeTagged_extend hCat hK hI hcov hextW hc]
    rfl
  · rw [hcW, hcr, exprLegs_extend hK hext' hI.backward hI.exprsBelow hon _ hc,
      exprLegs_extend hK hextW hI.backward hI.exprsBelow hon _ hc]
  · intro q κ c sd hs hκ
    have hκ' : κ ∈ r'.trees.flatMap RTree.keys := by
      obtain ⟨its, hits, it, hit, rfl⟩ := hκ
      have hfm : r'.faces.getD f ([], [], 0) ∈ r'.faces := by
        rw [List.getD_eq_getElem _ _ hf']; exact List.getElem_mem hf'
      have hall : it ∈ r'.allItems :=
        List.mem_flatMap.mpr ⟨_, hfm, by
          simp only [List.mem_flatten]; exact ⟨its, hits, hit⟩⟩
      obtain ⟨t, ht, hitt⟩ := List.mem_flatMap.mp (hI'.itemsOfTrees it hall)
      exact List.mem_flatMap.mpr ⟨t, ht, RTree.key_mem_of_ritems_path t it hitt⟩
    refine sideOcc_of_state_sub (R := R) (r' := r') (σ := σ') rfl (fun x => (hEq.1 x).trans Iff.rfl)
      (fun x => (hEq.2.1 x).trans Iff.rfl) hInv'.crossNd (Record.sl_post_trees_perm ops test scale hS h hf)
      (Record.slPost_keys hI hS hcnt) hκ' hs

end Other

end SymPlGH.Paper.Section14Record
