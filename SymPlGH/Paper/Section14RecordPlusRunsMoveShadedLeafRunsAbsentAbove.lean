module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentRetire
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostPieces
public import SymPlGH.Paper.Section14RecordPlusRunsCoveredShrink
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtend
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordPlusRunInv

/-!
# The nodes of the normal form of the hub occur nowhere after the merge (Lemma 14.40)

At the record after the merge, with any state of trees whose nodes lie below its program, a node of the normal form
of the hub occurs nowhere (`Record.slPost_absentAbove`). The contents of the faces other than `W` are old contents,
renamed, which read no new node. The content of `W` is reached from the old content of `W` by rotations, the box of
the closed tree of the leaf with its regroupings and cups, the juxtaposition, the closing of its block and the closings
of the removed crossings of the hub: every node of the program that these steps refer to is an old node, a node of the
trees before the normal forms, a node of the normal form of the leaf, or a dual or a letter appended after the
normal forms, and none of them reaches a node of the normal form of the hub (`Record.slCl_free`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

namespace Record

variable {r : Record} {d : ℕ}

/-- The program of the normal forms extends the program after the normal form of the hub. -/
theorem slProgram_hub (r : Record) (d : ℕ) :
    ∃ m, r.slProgram d = ((r.slHubPre d).norm (r.slHubS d)).2.1.1 ++ m := by
  unfold slHubPre slHubS
  have hp : r.slProgram d = ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 := rfl
  cases hs : r.graph.slSide d
  · exact ⟨[], by simp [hp]⟩
  · obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
    refine ⟨b, ?_⟩
    simp only [ite_true]
    rw [hp, hb, show (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) from Record.slParts_nx r d]

end Record

section ExtHelp

theorem program_extends' (r : Record) (ws : WordProgram) (h : ∃ more, ws = r.program ++ more) :
    r.Extends { r with program := ws } := extends_program_sl r h

theorem slRetire_ext {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) : rf.1.Extends (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  simp only
  set rb := slBoxOf ops scale s t N rf.1
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb
  set rbc := slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) rbg
  set rbo := slRegroupOut V cf rbc
  set nV := slRegroupNodes rbo.1.program V
  have eR : rf.1.Extends rbo.1 := slExt_trans (slBoxOf_ext ops scale s t N rf.1) (slExt_trans (slRegroup_ext _ rb)
    (slExt_trans (slCupChain_ext _ _ rbg) (slRegroupOut_ext V cf rbc)))
  have e₁ : rbo.1.Extends ({ rbo.1 with program := nV.2 } : Record) :=
    extends_program_sl rbo.1 (slRegroupNodes_grow _ _)
  refine slExt_trans (slExt_trans eR e₁) (slExt_trans (slJuxtStep_ext ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2))
    (slExt_trans (slRotItems_extends ops _ _) (slCloseItems_ext _ _ _)))

end ExtHelp

section Free

variable {R : Record} {q : ℕ} (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length)
include hB hq

/-- **The nodes of the trees before the normal forms do not reach a node of the normal form of the hub.** -/
theorem slPre_good {r : Record} {d : ℕ} (hle : (r.sbParts d).sLL.2.length ≤ q) {p : ℕ}
    (hp : p < (r.sbParts d).sLL.2.length) : VacGood R.program q p := slGood_lt hB hq (by omega)

end Free

section Main

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D}

/-- **The content of the merged face avoids every node of the normal form of the hub**, in a record with the program
and the expressions of the move. -/
theorem Record.slCl_free {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) (scale : ℕ → ℕ) {r : Record} {d N : ℕ}
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hFR : Cat.FlatReach)
    (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d) (hf : r.graph.slFinal d = false)
    (hcov : Record.Covered Cat K r) {R : Record} (hRp : R.program = (r.slCl ops scale d N).1.program)
    (hRe : R.exprs = (r.slCl ops scale d N).1.exprs) (hB : Backward R.program) {q : ℕ}
    (hlo : (r.slHubS d).1.length ≤ q) (hhi : q < ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length) :
    (∀ c < r.exprs.length, R.VacNodeFree Cat K q c ∧ R.VacLegsFree K q c) ∧
      R.VacNodeFree Cat K q (r.slCl ops scale d N).2.1.node ∧ R.VacLegsFree K q (r.slCl ops scale d N).2.1.node := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨em, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hrun hA
  have hcnt := sl_hub_counts hde hu hA
  set G := VacGood R.program q with hG
  obtain ⟨mR, hmR⟩ := slCl_prog_hub ops scale r d N
  have hq : q < R.program.length := by rw [hRp, hmR, List.length_append]; omega
  have hext : (r.slCl ops scale d N).1.Extends R := ⟨⟨[], by rw [hRp]; simp⟩, ⟨[], by rw [hRe]; simp⟩⟩
  -- the bounds of the programs
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := Record.slHubS_prog r d
  obtain ⟨⟨mr, hmr⟩, -, -, -⟩ := Record.sb_sLL_spec hrun d
  have hL0 : (r.sbParts d).sLL.2.length ≤ q := by
    have := congrArg List.length hm₁; rw [List.length_append] at this; omega
  have hr0 : r.program.length ≤ q := by
    have := congrArg List.length hmr; rw [List.length_append] at this; omega
  have pre : ∀ p, p < (r.sbParts d).sLL.2.length → G p := fun p hp => slPre_good hB hq hL0 hp
  have hpreT : ∀ t ∈ r.slPreTrees d, t.NodesBelow (r.sbParts d).sLL.2.length := Record.slPre_below hrun d
  have hTx := hpreT _ (Record.slTx_mem_pre hS)
  have hTy := hpreT _ (Record.slTy_mem_pre hS)
  have hTu : (r.slTu₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact hTx
    · rw [Record.slTu₀_side_true r d hs]; exact hTy
  obtain ⟨mP, hmP⟩ := Record.slProgram_hub r d
  obtain ⟨mC, hmC⟩ := slCl_prog ops scale r d N
  have hPq : q < (r.slProgram d).length := by rw [hmP, List.length_append]; omega
  have hW := slFaceShape_of_denotes hde hu hrun hA hf
  -- the old nodes
  obtain ⟨mS, hmS⟩ := Record.slProgram_extends hrun d
  have hRold : ∃ more, R.program = r.program ++ more := ⟨mS ++ mC, by rw [hRp, hmC, hmS, List.append_assoc]⟩
  have hgrow : Record.ProgGrow r { r with program := R.program } := ⟨hRold, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r { r with program := R.program } := ⟨hCat, hNew, hK, hrun.growInv, hcov, hgrow⟩
  have hon := itemsOn_of_wellTyped hrun.typed
  -- the extensions along the pipeline
  have X₄ : (r.slRf₄ ops scale d N).1.Extends R :=
    slExt_trans (slStubCloses_ext (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N)) hext
  have X₃ : (r.slRf₃ ops scale d N).1.Extends R :=
    slExt_trans (slRotItems_extends ops _ (r.slRf₃ ops scale d N)) X₄
  have X₂ : (r.slRf₂ ops d).1.Extends R :=
    slExt_trans (slRetire_ext ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d)) X₃
  have X₁ : (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)).1.Extends R :=
    slExt_trans (slRotItems_extends ops _ _) X₂
  have X₀ : (r.slRf₀ d).1.Extends R := slExt_trans (slRotItems_extends ops _ _) X₁
  have hextR : r.Extends R := slExt_trans (program_extends' r (r.slProgram d) ⟨mS, hmS⟩) X₀
  have old : ∀ c < r.exprs.length, R.VacNodeFree Cat K q c ∧ R.VacLegsFree K q c := by
    intro c hc
    refine ⟨fun x hx => ?_, fun la hla i b hib => ?_⟩
    · have e₁ := nodeTagged_of_plusAt (Cat := Cat) (K := K) hx
      rw [nodeTagged_extend hCat hK hrun hcov hextR hc] at e₁
      rw [← e₁]
      exact vacLeavesFree_rename E hr0 hq _
    · rw [exprLegs_extend hK hextR hrun.backward hrun.exprsBelow hon c hc] at hla
      have hin := Record.exprLegs_inProgram K r hrun.typed c la hla _ hib
      exact slGood_lt hB hq (by simp only [Item.InProgram] at hin; omega)
  -- the start
  have hWlt : (r.slW d).2.2 < r.exprs.length :=
    Record.ProgGrow.content_lt hrun.growInv (Record.slGrow_progGrow hrun d) hW.W_lt
  have S₀ : SlFree Cat K R q (r.slRf₀ d) := by
    refine ⟨hPq, ?_, ?_⟩
    · show (r.slFormOf (r.slW d).2.2).node < r.exprs.length
      rw [Record.slFormOf_node]; exact hWlt
    · show R.VacNodeFree Cat K q (r.slFormOf (r.slW d).2.2).node ∧ R.VacLegsFree K q (r.slFormOf (r.slW d).2.2).node
      rw [Record.slFormOf_node]; exact old _ hWlt
  have S₁ := slFree_rotItems hB hFR hq ops _ _ X₁ S₀
  have S₂ : SlFree Cat K R q (r.slRf₂ ops d) := slFree_rotItems hB hFR hq ops _ _ X₂ S₁
  -- the nodes of the retirement
  have hstubs : ∀ y ∈ r.slStubs d, G y.2.1 := by
    intro y hy
    rw [Record.sl_stubs_eq] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact pre _ (RTree.deadCross_node _ hTx y hy)
    · exact pre _ (RTree.deadCross_node _ hTy y hy)
  have ht : (r.slLeafTree d).NodesOK G := by
    have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
    have hny : (r.slParts d).ny = (r.slTy d).norm (r.slParts d).nx.2.1 := Record.slParts_ny r d
    have hP : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
    have hRP : R.program = (r.slParts d).ny.2.1.1 ++ mC := by rw [hRp, hmC, hP]
    unfold Record.slLeafTree
    cases hs : r.graph.slSide d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
      rw [hnx]
      refine RTree.norm_nodesOK (r.slTx d) (r.sbS₀ d) ⟨b ++ mC, ?_⟩ (fun a ha ha' => ?_)
        (RTree.nodesOK_of_below pre _ hTx)
      · rw [hRP, hny, hb, hnx, List.append_assoc]
      · have e : (r.slHubS d).1 = ((r.slTx d).norm (r.sbS₀ d)).2.1.1 := by
          unfold Record.slHubS; rw [hs, ← hnx]; rfl
        rw [e] at hlo; omega
    · simp only [↓reduceIte]
      rw [hny]
      refine RTree.norm_nodesOK (r.slTy d) (r.slParts d).nx.2.1 ⟨mC, by rw [hRP, hny]⟩ (fun a ha ha' => ?_)
        (RTree.nodesOK_of_below pre _ hTy)
      have e : ((r.slHubPre d).norm (r.slHubS d)).2.1.1 = (r.slParts d).nx.2.1.1 := by
        unfold Record.slHubPre Record.slHubS; rw [hs, hnx]; rfl
      rw [e] at hhi; omega
  have hc : ∀ y ∈ (r.slTu₀ d).clearStubs.contour, G y.1 := fun y hy =>
    pre _ (RTree.contour_below _ (RTree.nodesBelow_clearStubs _ hTu) y hy)
  have hcups : ∀ c ∈ slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d), G c.2.2.1 := by
    intro c hc'
    unfold slStubCups at hc'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
    exact hstubs y (List.mem_filter.mp (List.mem_mergeSort.mp hy)).1
  have hV : ∀ y ∈ r.slV d, G y.1 := fun y hy => pre _ (RTree.contour_below _ hTu y (List.mem_of_mem_take hy))
  have hJI : ∀ y ∈ stretchContour ((r.sbParts d).J ++ (r.sbParts d).I), G y.1 := by
    intro y hy
    obtain ⟨f, hf, hy⟩ := List.mem_flatMap.mp hy
    have := RTree.contour_below f.2 (Record.sb_JI_fine hrun d f hf).1 y hy
    exact slGood_lt hB hq (by omega)
  have hsub : ∀ (fs : List (Bool × RTree)), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
      ∀ y ∈ stretchContour fs, G y.1 := by
    intro fs hfs y hy
    obtain ⟨f, hf, hy⟩ := List.mem_flatMap.mp hy
    exact hJI y (List.mem_flatMap.mpr ⟨f, hfs f hf, hy⟩)
  have hdual : ∀ (l : List (ℕ × Bool)), (∀ y ∈ l, G y.1) → ∀ y ∈ dualList l, G y.1 := by
    intro l hl y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hl z (List.mem_reverse.mp hz)
  have hCf : ∀ y ∈ r.slCfine d, G y.1 := by
    have hI' := hsub (r.sbParts d).I (fun f hf => List.mem_append_right _ hf)
    have hL' := hsub (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)
      (fun f hf => (List.mem_filter.mp hf).1)
    intro y hy
    unfold Record.slCfine at hy
    split at hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact hL' y hy
      · exact hdual _ hI' y hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact hI' y hy
      · exact hdual _ hL' y hy
  have S₃ : SlFree Cat K R q (r.slRf₃ ops scale d N) :=
    slFree_retire hB hFR hq ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d) X₃ S₂ ht hc hcups hV
      (fun C hC => by cases hC; exact hCf)
  have S₄ : SlFree Cat K R q (r.slRf₄ ops scale d N) := slFree_rotItems hB hFR hq ops _ _ X₄ S₃
  have S₅ := slFree_stubCloses hB hFR hq (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N) hext S₄
    (fun y hy => hstubs y (List.mem_filter.mp hy).1)
  exact ⟨old, S₅.2.2⟩

/-- **The nodes of the normal form of the hub occur nowhere after the merge**, at a record of the run where the move
applies outside the final digon. -/
theorem Record.slPost_absentAbove {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r r' : Record} {d N : ℕ} (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hFR : Cat.FlatReach) (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedLeaf d) (hP : PlusInv Cat K (r.slGrow d)) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hf : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N)
      (r.slHubS d).1.length ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length := by
  intro σs hc hr hle q h₁ h₂
  have hrun : RunInv K r := hH.1
  obtain ⟨N', hN', hpr, -, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
  rw [hN] at hN'; cases hN'
  set W := (r.slPostX d ops scale N).withState σs (r.slPostFaces d ops scale N) with hWdef
  have hWp : W.program = (r.slCl ops scale d N).1.program := rfl
  have hB : Backward W.program := by rw [hWp, ← hpr]; exact hH'.1.backward
  obtain ⟨mS, hmS⟩ := Record.slProgram_extends hrun d
  have hcov : Record.Covered Cat K r :=
    Record.covered_shrink (r' := r.slGrow d) hCat hK hrun.backward hrun.exprsBelow ⟨mS, hmS⟩ rfl hP.covered
  obtain ⟨hold, hW⟩ := Record.slCl_free ops scale hCat hNew hK hFR hH hA hf hcov (R := W) hWp rfl hB
    (q := q) (by omega) h₂
  obtain ⟨mR, hmR⟩ := slCl_prog_hub ops scale r d N
  have hq : q < W.program.length := by rw [hWp, hmR, List.length_append]; omega
  refine Record.absent_of_ports (fun f hf' => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · have hfl : f < r.faces.length := by
      have : W.faces.length = r.faces.length := by
        show (r.slPostFaces d ops scale N).length = _; simp [Record.slPostFaces]
      omega
    have hcf : Record.faceContent W f = if f = Section14Record.faceOf r (r.graph.L d) then
        (r.slCl ops scale d N).2.1.node else (r.faces[f]).2.2 := by
      unfold Record.faceContent
      show ((r.slPostFaces d ops scale N).getD f ([], [], 0)).2.2 = _
      unfold Record.slPostFaces
      rw [List.getD_eq_getElem _ _ (by simpa using hfl), List.getElem_mapIdx]
      split <;> rfl
    rw [hcf]
    split
    · exact Record.VacNodeFree.tagged hW.1 hq
    · have hc' : (r.faces[f]).2.2 < r.exprs.length := by
        have := Record.ProgGrow.content_lt hrun.growInv (Record.slGrow_progGrow hrun d) hfl
        unfold Record.faceContent at this; rwa [List.getD_eq_getElem _ _ hfl] at this
      exact Record.VacNodeFree.tagged (hold _ hc').1 hq
  · rw [Record.withState_cross] at hy
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hy
    have := hc c hc'
    exact (hF W.program hB c.2.1 (by omega) q hq).2.2 (by omega)
  · rw [Record.withState_reads] at hy
    have := hr y hy
    exact (hF W.program hB y.2.1 (by omega) q hq).2.2 (by omega)

end Main

end SymPlGH.Paper.Section14Record
