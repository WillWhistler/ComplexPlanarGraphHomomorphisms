module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverMerged
public import SymPlGH.Paper.Section14RecordPlusRunsSlotOccTensor
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion

/-!
# The merged face after the shaded doubled leaf with `W` unrotated (proof of Lemma 14.23)

In the bare case with no rotation of the content of `W` the merged content juxtaposes the old content of `W` with the
box of the leaf. Along the normal forms the face `W` with the merged entries stays covered, so the merged face with the
old content of `W` is covered (`shadedLeafOpAt_wCover`); as the first factor of the juxtaposition the old content keeps
its occurrences, and the box adds no letter, so the merged face is covered (`shadedLeafOpAt_mergedCover_unrotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slJuxtStep_getElem (f₂ : BVForm) (rf : Record × BVForm) :
    (slJuxtStep ops f₂ rf).1.exprs[(slJuxtStep ops f₂ rf).2.node]? = some (.juxt rf.2.node f₂.node) := by
  unfold slJuxtStep; exact pushExprs_getElem? _ _ 4 _ rfl

end Steps

/-- **The record after the move with the old content of `W` on the merged face.** -/
def Record.slS₁ (r r' : Record) (d : ℕ) : Record :=
  let g := r'.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)
  { r' with faces := r'.faces.set (Section14Record.faceOf r (r.graph.L d)) (g.1, g.2.1, (r.slW d).2.2) }

section W

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The merged face with the old content of `W` is covered**, when the merged reading before the normal forms is
the reading of `W` re-keyed and no crossing of the hub is removed. -/
theorem shadedLeafOpAt_wCover {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = false) (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hFC : FaceCover Cat K ({ r with program := r'.program } : Record))
    (hread : Record.faceReading (r.slWx d) = (Record.faceReading (r.slW d)).map (r.slRR d))
    (hlt : faceOf r (r.graph.L d) < r.faces.length)
    (hpc : PiecesOK (treesState (r.slPreTrees d) (r.sbS₀ d)).cits (r.slPreX d))
    (hfree : ∀ g ∈ r.slPreX d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst)
    (hitems : ∀ g ∈ r.slPreX d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key < (r.sbS₀ d).2)
    (hst : r.slStubsH d = []) (hI' : RunInv K r') :
    FaceCoverAt (Cat := Cat) (K := K) (Record.slS₁ r r' d) (faceOf r (r.graph.L d)) := by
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
  have hI₀ := Record.sl_stepInv_gen hI hS hcnt ⟨mws, hmws⟩ hCat hNew hK hF hcov hRB hitems
  have hu : StubsUnread (r.slStepsT d) (r.sbS₀ d).2 (r.slPreX d) := by
    intro key p inv hx
    have hm : (key, p, inv) ∈ NormStep.stubs (r.slParts d).steps := by
      rw [← Record.slStepsT_step]
      exact List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨TStep.stub key p inv, hx, rfl⟩, rfl⟩
    have hkey : key ∈ (NormStep.stubs (r.slParts d).steps).map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    refine ⟨?_, fun g hg its hits it hit e' => hfree g hg its hits it hit (e' ▸ hkey)⟩
    have hlt' := (Record.slPre_keys hI hS hcnt).2
    have hm' : (key, p, inv) ∈ r.slStubs d := hm
    rw [Record.sl_stubs_eq] at hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact hlt' key (List.mem_flatMap.mpr ⟨r.slTx d, Record.slTx_mem_pre hS,
        RTree.mem_deadCross_keys (List.mem_map_of_mem (f := Prod.fst) hm')⟩)
    · exact hlt' key (List.mem_flatMap.mpr ⟨r.slTy d, Record.slTy_mem_pre hS,
        RTree.mem_deadCross_keys (List.mem_map_of_mem (f := Prod.fst) hm')⟩)
  have hP₀ := slW₀x_cover (Cat := Cat) (K := K) (ws := r'.program) hI hS hcnt hFC hread hlt
  obtain ⟨σ', hEq, hInv', hcovW⟩ := faceCover_foldD E hF hRB (r.slStepsT d) _ _ (r.slPreX d)
    (Record.sl_runD hI hS hcnt) ⟨mws, hmws⟩ hI₀ hle hpc hu hP₀
  set W₁ := R.withState σ' (facesAfter ((r.slStepsT d).map TStep.step) (r.slPreX d)) with hW₁
  set j₀ := (r.slPreFaces d).length with hj₀
  have hjL : j₀ < (r.slPreX d).length := by rw [Record.slPreX_length]; omega
  have hjW : j₀ < W₁.faces.length := by
    show j₀ < (facesAfter _ (r.slPreX d)).length
    unfold facesAfter; rw [List.length_map]; exact hjL
  have hWj : W₁.faces.getD j₀ ([], [], 0) = ((r.slWx d).1, (r.slWx d).2.1.map
      (NormStep.applyAll ((r.slStepsT d).map TStep.step)), (r.slWx d).2.2) := by
    show (facesAfter _ (r.slPreX d)).getD j₀ ([], [], 0) = _
    unfold facesAfter
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjL), List.getElem_map,
      ← List.getD_eq_getElem _ ([], [], 0) hjL, Record.slPreX_getD_last]
  have hlt'' : faceOf r (r.graph.L d) < r'.faces.length := by rw [hfa, List.length_mapIdx]; exact hlt
  have hr'W : r'.faces.getD (faceOf r (r.graph.L d)) ([], [], 0) = r.slMerged ops scale d N := by
    rw [hfa, List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx, if_pos rfl]
  have hs₁ : (Record.slS₁ r r' d).faces.getD (faceOf r (r.graph.L d)) ([], [], 0) =
      ((r'.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)).1,
        (r'.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)).2.1, (r.slW d).2.2) := by
    show (r'.faces.set _ _).getD _ _ = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlt''), List.getElem_set_self]
  have hc : (r.slW d).2.2 < r.exprs.length := Record.ProgGrow.content_lt hI.growInv hgrow hlt
  have hext₁ : r.Extends (Record.slS₁ r r' d) := ⟨⟨m₀ ++ mws, by
    show r'.program = _; rw [hmws, hm₀, List.append_assoc]⟩, ⟨new, hnew⟩⟩
  have hextW : r.Extends W₁ := ⟨⟨m₀ ++ mws, by show r'.program = _; rw [hmws, hm₀, List.append_assoc]⟩,
    ⟨[], by show r.exprs = _; simp⟩⟩
  have hon := itemsOn_of_wellTyped hI.typed
  have hcW : Record.faceContent W₁ j₀ = (r.slW d).2.2 := by unfold Record.faceContent; rw [hWj]; rfl
  have hc₁ : Record.faceContent (Record.slS₁ r r' d) (faceOf r (r.graph.L d)) = (r.slW d).2.2 := by
    unfold Record.faceContent; rw [hs₁]
  refine faceCoverAt_ofFace (r := W₁) (r' := Record.slS₁ r r' d) rfl
    (by show _ < (r'.faces.set _ _).length; rw [List.length_set]; exact hlt'') hjW ?_ ?_ ?_ ?_ hcovW
  · rw [hs₁, hWj, hr'W]
    show r.slMents' d = _
    have hfil : r.slMents' d = r.slMents d := by
      unfold Record.slMents'; rw [hst]; simp
    rw [hfil, Record.slStepsT_step]
    unfold Record.slMents Record.slWx Record.slMents₀
    simp only [List.map_map]
    rfl
  · rw [hcW, hc₁, nodeTagged_extend hCat hK hI hcov hext₁ hc, nodeTagged_extend hCat hK hI hcov hextW hc]
    rfl
  · rw [hcW, hc₁, exprLegs_extend hK hext₁ hI.backward hI.exprsBelow hon _ hc,
      exprLegs_extend hK hextW hI.backward hI.exprsBelow hon _ hc]
  · intro q κ c sd hs hκ
    have hκ' : κ ∈ r'.trees.flatMap RTree.keys := by
      obtain ⟨its, hits, it, hit, rfl⟩ := hκ
      rw [hs₁] at hits
      have hfm : r'.faces.getD (faceOf r (r.graph.L d)) ([], [], 0) ∈ r'.faces := by
        rw [List.getD_eq_getElem _ _ hlt'']; exact List.getElem_mem hlt''
      have hall : it ∈ r'.allItems :=
        List.mem_flatMap.mpr ⟨_, hfm, by simp only [List.mem_flatten]; exact ⟨its, hits, hit⟩⟩
      obtain ⟨t, ht, hitt⟩ := List.mem_flatMap.mp (hI'.itemsOfTrees it hall)
      exact List.mem_flatMap.mpr ⟨t, ht, RTree.key_mem_of_ritems_path t it hitt⟩
    exact sideOcc_of_state_sub (R := R) (r' := r') (σ := σ') rfl (fun x => (hEq.1 x).trans Iff.rfl)
      (fun x => (hEq.2.1 x).trans Iff.rfl) hInv'.crossNd (Record.sl_post_trees_perm ops test scale hS h hf)
      (Record.slPost_keys hI hS hcnt) hκ' hs

/-- **The merged face is covered when its content juxtaposes the old content of `W` with a box**, from the merged face
with the old content of `W` covered: the box adds no letter to the reading. -/
theorem shadedLeafOpAt_mergedCover_juxt {r r' : Record} {d : ℕ} (hS' : StageInv K letters r')
    (hl : Cat.WordsListed r'.program) (hold : Cat.OldWords r'.program) (hcov' : r'.Covered Cat K)
    (hlt : faceOf r (r.graph.L d) < r'.faces.length) {b : ℕ}
    (hj : r'.exprs[Record.faceContent r' (faceOf r (r.graph.L d))]? = some (.juxt (r.slW d).2.2 b))
    (hW : FaceCoverAt (Cat := Cat) (K := K) (Record.slS₁ r r' d) (faceOf r (r.graph.L d))) :
    FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d)) := by
  set iW := faceOf r (r.graph.L d) with hiW
  set j := Record.faceContent r' iW with hjdef
  set a := (r.slW d).2.2 with ha
  have hsl : (Record.slS₁ r r' d).faces.getD iW ([], [], 0) =
      ((r'.faces.getD iW ([], [], 0)).1, (r'.faces.getD iW ([], [], 0)).2.1, a) := by
    show (r'.faces.set _ _).getD _ _ = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlt), List.getElem_set_self]
  have hc₁ : Record.faceContent (Record.slS₁ r r' d) iW = a := by unfold Record.faceContent; rw [hsl]
  have hslots : Record.readingSlots Cat (Record.slS₁ r r' d) iW = Record.readingSlots Cat r' iW := by
    unfold Record.readingSlots; rw [hsl]; rfl
  have eT : Record.nodeTagged Cat K (Record.slS₁ r r' d) = Record.nodeTagged Cat K r' := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rfl
  have eL : (Record.slS₁ r r' d).exprLegs K = r'.exprLegs K := by funext i; unfold Record.exprLegs; rfl
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
  intro t ht
  -- the legs and the expansion of the juxtaposition
  have hl₀ := ht
  rw [exprLegs_eq K r' j hjl, hje] at hl₀
  simp only [ENode.legs] at hl₀
  by_cases haj : a < j
  · by_cases hbj : b < j
    · rw [if_pos haj, if_pos hbj] at hl₀
      obtain ⟨la, hla, hl₁⟩ := Option.bind_eq_some_iff.mp hl₀
      obtain ⟨lb, hlb, hl₂⟩ := Option.map_eq_some_iff.mp hl₁
      simp only [Prod.mk.injEq, List.append_eq_nil_iff] at hl₂
      obtain ⟨⟨hsa, hsb⟩, ht'⟩ := hl₂
      have hla' : r'.exprLegs K a = some ([], la.2) := by rw [hla, ← hsa]
      have hlb' : r'.exprLegs K b = some ([], lb.2) := by rw [hlb, ← hsb]
      obtain ⟨x, hx⟩ := Record.plusAt_some hl hold hS'.typed hcov' hla'
      obtain ⟨y, hy⟩ := Record.plusAt_some hl hold hS'.typed hcov' hlb'
      obtain ⟨-, hpj⟩ := plusAt_juxt Cat K hj haj hbj hx hy hla' hlb'
      have htag : Record.nodeTagged Cat K r' j = .tensor x y := nodeTagged_of_plusAt Cat K hpj
      have hxa : Record.nodeTagged Cat K r' a = x := nodeTagged_of_plusAt Cat K hx
      -- the cover of the old content of `W`
      have hW₀ := hW la.2 (by rw [hc₁, eL]; exact hla')
      have hW₁ : Record.SlotOcc Cat K (Record.slS₁ r r' d) (Cat.ports r'.program la.2) (Record.readingSlots Cat r' iW)
          ((tgtL (Cat.plusProgram r'.program) x 0).map (WPos.content iW)) := by
        have h' := hW₀
        rw [hc₁, eT, hxa, hslots] at h'
        exact h'
      have hS₀ : (Record.readingSlots Cat r' iW).length = Cat.pLen r'.program (Cat.ports r'.program la.2) := hW₁.1
      -- the box has no letters
      have hpl := Record.pLen_faceTarget (Cat := Cat) hS' hlt ht
      rw [← ht', ports_append_sl, pLen_append] at hpl
      have hb0 : Cat.pLen r'.program (Cat.ports r'.program lb.2) = 0 := by omega
      have hty := (Record.nodeTagged_lengths hl hold hS'.typed hcov' hlb' (leafCount x)).2
      rw [nodeTagged_of_plusAt Cat K hy, hb0] at hty
      have hT₂ : tgtL (Cat.plusProgram r'.program) y (leafCount x) = [] := by
        apply List.eq_nil_of_length_eq_zero
        show ((runTgt (Cat.plusProgram r'.program) y (leafCount x)).map Prod.fst).length = 0
        rw [List.length_map]; exact hty
      have hL := Record.SlotOcc.tensorLeft (s₀ := Record.slS₁ r r' d) (s := r') (f₀ := iW) (m := iW)
        (W := Cat.ports r'.program la.2) (S := Record.readingSlots Cat r' iW) id rfl hlt
        (fun q κ c sd hs => ⟨hs, fun k => rfl⟩) (B := y) (by rw [htag, hc₁, eT, hxa]) (by
          rw [hc₁, eT, hxa]; exact hW₁)
      rw [hc₁, eT, hxa, List.map_id] at hL
      rw [htag, ← ht', ports_append_sl, tgtL_tensor, Nat.zero_add, hT₂, List.append_nil]
      have hR := Record.slotOcc_of_pLen_zero (Cat := Cat) (K := K) (r := r') hb0
      have e := Record.SlotOcc.append hL hR
      simp only [List.append_nil] at e
      exact e
    · rw [if_pos haj, if_neg hbj] at hl₀
      simp at hl₀
  · rw [if_neg haj] at hl₀; cases hl₀

end W

end SymPlGH.Paper.Section14Record
