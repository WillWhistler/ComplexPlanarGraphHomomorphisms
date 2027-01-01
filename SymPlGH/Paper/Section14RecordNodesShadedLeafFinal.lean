module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafHubNorm
public import SymPlGH.Paper.Section14RecordWiringShadedLeafConcrete

/-!
# The shaded doubled leaf writes every node for consecutive items (Lemma 14.39 (b))

At a record of the run where the shaded doubled leaf applies, every concatenation and every dual that the move writes
is written for items consecutive in a round of the record before the move, of the record before the box
(`Record.slPreBox`), away from the final digon of the record after the merge (`Record.slPostMerge`), or of an
intermediate diagram of the operations on a closed tree on the way from the record before the box to the record after
the move: the strings (`Record.sl_strings_nodes`), the normal forms of the closed trees (`Record.slX_nodes`,
`Record.slY_nodes`), away from the final digon the normal form of the hub (`Record.slPost_nodes`), and the duals of
the pipeline (`Record.slCl_progAdds`, `Record.slFinal_progAdds`). So the shaded doubled leaf on records writes every
node for consecutive items (`shadedLeafOp_moveSpecNodes_of`), at the matrix of the datum too (`concrete_slNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **The shaded doubled leaf on records writes every node for consecutive items** (Lemma 14.39 (b)): at a record of
the run keeping the invariant of the expansion and the cover of its faces, where the shaded doubled leaf applies, from
the stages of its row. -/
theorem shadedLeafOp_moveSpecNodes_of
    (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hP : MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hF : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRow : SLPreBoxRow D Cat K Kt letters decs PM ops test scale)
    (hPreO : SLPreBoxOccs D Cat K Kt letters decs PM ops test scale)
    (hBoxO : SLBoxOccs D Cat K Kt letters decs PM ops test scale)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedMergeFactsNonfinal D Cat K Kt letters decs PM ops test scale)
    (hSteps : SLPostSteps D Cat K Kt letters decs PM ops test scale) :
    MoveSpecNodes Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH hA hI hT hRS r' hop
  have hM' := hM x r d hH hA
  rw [hop] at hM'
  have hH' := hM'.1
  have hcov' : Record.Covered Cat K r' := (hP x r d hH hA hI hT hRS r' hop).1.covered
  have hI₀ := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', -, -, hfs⟩ := sl_applies_slDart hde hu hA
  set d' := r.graph.slDart d with hd'
  have hop' : shadedLeafOpAt ops test scale r d' = some r' := hop
  have h : SLShape r d' := slShape_of_denotes hde hu hI₀ ha'
  have hWE := slWEnds_of_denotes hde hu hI₀ ha'
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d' < r.graph.count := ha'.1
  have hRL : r.graph.R (r.graph.L d') = r.graph.F d' := by rw [← hWE.RF, (hRR _ (hFc d' hdc)).2]
  have hFF : r.graph.F (r.graph.F d') = d' := by
    show r.graph.L (r.graph.R (r.graph.F d')) = d'
    rw [hWE.RF]; exact ha'.2.1
  have hcovr := Record.crossSides_read hde hu hcl.1 (hI₀.stageInv hon)
  have hcovI := Record.treeNodes_read hde hu hcl.1 (hI₀.stageInv hon)
  have hG := plusInvCover_slGrow Cat K hCat hNew hK hI₀ d' ⟨hI.1, hI.2.1⟩
  have hPG := hG.1
  have hFCG := hG.2
  -- the programs
  have hprefix : r.program <+: r'.program := shadedLeafOp_prefix hI₀ hop
  obtain ⟨⟨more, hmore, -⟩, ⟨new, hnew, -⟩⟩ := shadedLeafOp_grows ops test scale hop'
  have hW : r.slProgram d' <+: r'.program := ⟨more, by rw [← hmore]⟩
  obtain ⟨msl, hmsl⟩ := Record.slProgram_sLL hI₀ d'
  have hsLL : (r.sbParts d').sLL.2 <+: r'.program := List.IsPrefix.trans ⟨msl, hmsl.symm⟩ hW
  obtain ⟨⟨mP, hmP⟩, -, -, -⟩ := Record.sb_sLL_spec hI₀ d'
  have hN₀ : r.program.length ≤ (r.sbParts d').sLL.2.length := by rw [hmP]; simp
  have hnx : (r.sbParts d').sLL.2.length ≤ (r.slParts d').nx.2.1.1.length := by
    obtain ⟨m, hm⟩ := RTree.norm_grow (r.slTx d') ((r.sbParts d').sLL.2, 2 * r.sbKeyBound + 1 +
      (r.sbParts d').sL.1.length)
    rw [Record.slParts_nx, hm]; simp
  have hny : (r.slParts d').nx.2.1.1.length ≤ (r.slProgram d').length := by
    obtain ⟨m, hm⟩ := RTree.norm_grow (r.slTy d') (r.slParts d').nx.2.1
    show _ ≤ (r.slParts d').ny.2.1.1.length
    rw [Record.slParts_ny, hm]; simp
  -- the record before the box
  obtain ⟨hpre, hrowPre⟩ := slPreBox_stage hM hP hCat hNew hK htr hF hWL hOW hRow hPreO x r d hH hA hI hT hRS r' hop
  -- the leaf and, in the final digon, the hub: their closed trees
  have hleaf : r'.HoldsContour (r.slLeafTree d') := by
    cases hfin : r.graph.slFinal d'
    · obtain ⟨N, hN, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop' hfin
      exact Record.sl_leaf_holds ops scale test hop' hN
    · obtain ⟨N, -, hN, -⟩ := shadedLeafOpAt_final ops test scale hop' hfin
      exact Record.sl_leaf_holds ops scale test hop' hN
  -- the nodes: the strings, the normal forms, the pipeline
  set Ls : List Record := r :: (([r.slPreBox ops r' d'] ++
    (if r.graph.slFinal d' then [] else
      [r.slPostMerge d' ops scale ((test (r.graph.slSide d', r.slLeafTree d', r.slProgram d')).getD 0)])) ++ [r'])
    with hLs
  set Q : List (ℕ × Bool) → Prop := fun L => (∃ s ∈ Ls, s.ItemsConsecutive L ∨ s.RotConsecutive K L) ∨
    ∃ s u, [s, u].Sublist Ls ∧ s.TreeConsecutive r'.program r.program.length u L with hQ
  have mr : r ∈ Ls := by simp [hLs]
  have mB : r.slPreBox ops r' d' ∈ Ls := by simp [hLs]
  have sBr : [r.slPreBox ops r' d', r'].Sublist Ls := by
    rw [hLs]
    refine List.Sublist.cons _ ?_
    rw [List.append_assoc]
    exact List.Sublist.cons_cons _ ((List.Sublist.refl [r']).trans (List.sublist_append_right _ _))
  have tree : ∀ L, (r.slPreBox ops r' d').TreeConsecutive r'.program r.program.length r' L → Q L :=
    fun L hL => .inr ⟨_, _, sBr, hL⟩
  have item : ∀ L, (r.ItemsConsecutive L ∨ (r.slPreBox ops r' d').ItemsConsecutive L) → Q L := fun L hL => by
    rcases hL with hL | hL
    · exact .inl ⟨r, mr, .inl hL⟩
    · exact .inl ⟨_, mB, .inl hL⟩
  have hA₁ : NodesFrom r'.program r.program.length r.program.length (r.sbParts d').sLL.2.length Q :=
    (Record.sl_strings_nodes ops r' hI₀ h hWE hRL hsLL).mono item
  have hA₄ : NodesFrom r'.program r.program.length (r.slProgram d').length r'.program.length Q := by
    have hS : ∀ a, r.slDualNodes d' a → ∃ La, WReads r'.program r.program.length a La ∧ Q (wlpDualPairs La) :=
      fun a ha => by
        obtain ⟨La, hLa, hc⟩ := Record.slNode_reading ops r' hI₀ h hWE.W_lt hsLL
          (Record.slDualNodes_slNode hI₀ h hcovI ha)
        exact ⟨La, hLa, item _ hc⟩
    cases hfin : r.graph.slFinal d'
    · obtain ⟨N, -, hprog, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop' hfin
      have hPA := Record.slCl_progAdds ops scale r d' N
      rw [← hprog] at hPA
      exact hPA.nodesFrom (List.prefix_refl _) hS
    · obtain ⟨N, N', -, -, hprog, -⟩ := shadedLeafOpAt_final ops test scale hop' hfin
      have hPA := Record.slFinal_progAdds ops scale r d' N N'
      rw [← hprog] at hPA
      exact hPA.nodesFrom (List.prefix_refl _) hS
  -- the normal forms, and the stages of the record after the merge
  have hmid : (NodesFrom r'.program r.program.length (r.sbParts d').sLL.2.length (r.slParts d').nx.2.1.1.length Q ∧
      NodesFrom r'.program r.program.length (r.slParts d').nx.2.1.1.length (r.slProgram d').length Q) ∧
      ∀ s ∈ (if r.graph.slFinal d' then [] else
        [r.slPostMerge d' ops scale ((test (r.graph.slSide d', r.slLeafTree d', r.slProgram d')).getD 0)]),
        PlusRunInvW Cat K s ∧ Record.RunRow Cat K r s ∧ s.program <+: r'.program := by
    cases hfin : r.graph.slFinal d'
    · -- away from the final digon
      obtain ⟨N, hN, hprog, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop' hfin
      have hNe : (test (r.graph.slSide d', r.slLeafTree d', r.slProgram d')).getD 0 = N := by rw [hN]; rfl
      simp only [Bool.false_eq_true, ite_false, hNe]
      have hFS := slFaceShape_of_denotes hde hu hI₀ ha' hfin
      have hcnt := sl_hub_counts hde hu ha'
      obtain ⟨nm', Dt', _, _, e', st', ds', c', y', k', hAt, -⟩ := slAt_of_holds D hH ha' (.inl hfin)
      obtain ⟨-, hseg⟩ := hAt.slSegU_items_of
      obtain ⟨-, -, hab, hpc⟩ := hSteps hF hFR hWL hOW hCat hNew hK x r r' d' N hH ha' hPG hFCG hop' hH' hcov' hfin hN
      have hRB : Backward (r.slCl ops scale d' N).1.program := hprog ▸ hI'.backward
      have hnear := Record.slPostMerge_nearCov ops scale N hI₀ h hFS hRR hdc hRL hFF hfin hseg hcovr
      have hHub := Record.slPost_nodes ops scale hI₀ h hFS hcnt hRB hab hpc hnear
      rw [← hprog] at hHub
      have hIt : ∀ L, (r.slPostMerge d' ops scale N).ItemsConsecutive L → Q L := fun L hL =>
        .inl ⟨_, by simp [hLs, hfin, hNe], .inl hL⟩
      refine ⟨?_, ?_⟩
      · cases hs : r.graph.slSide d'
        · -- the leaf at `x`, the hub at `y`
          have hcX : r.graph.slClosedX d' = true := by simp [DartCode.slClosedX, hs]
          have hlx : r'.HoldsContour (r.slParts d').nx.1 := by
            have := hleaf; unfold Record.slLeafTree at this; simpa [hs] using this
          have e₁ : (r.slHubS d').1.length = (r.slParts d').nx.2.1.1.length := by
            unfold Record.slHubS; simp [hs]
          have e₂ : ((r.slHubPre d').norm (r.slHubS d')).2.1.1.length = (r.slProgram d').length := by
            unfold Record.slHubPre Record.slHubS; simp only [hs, Bool.false_eq_true, ite_false]; rfl
          rw [e₁, e₂] at hHub
          exact ⟨(Record.slX_nodes ops r' h hcX hW hN₀ hlx).mono tree,
            (hHub.of_le (le_trans hN₀ hnx)).mono hIt⟩
        · -- the leaf at `y`, the hub at `x`
          have hcY : r.graph.slClosedY d' = true := by simp [DartCode.slClosedY, hs]
          have hly : r'.HoldsContour (r.slParts d').ny.1 := by
            have := hleaf; unfold Record.slLeafTree at this; simpa [hs] using this
          have e₁ : (r.slHubS d').1.length = (r.sbParts d').sLL.2.length := by
            unfold Record.slHubS; simp [hs]; rfl
          have e₂ : ((r.slHubPre d').norm (r.slHubS d')).2.1.1.length = (r.slParts d').nx.2.1.1.length := by
            unfold Record.slHubPre Record.slHubS; simp only [hs, ite_true]; rfl
          rw [e₁, e₂] at hHub
          exact ⟨(hHub.of_le hN₀).mono hIt,
            (Record.slY_nodes ops r' h hcY hW (le_trans hN₀ hnx) hly).mono tree⟩
      · -- the record after the merge
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        have hpost : PlusRunInvW Cat K (r.slPostMerge d' ops scale N) :=
          slBoxMergeStage_of hCat hNew hK htr hF hWL hOW hBox hFacts x r r' d' N hH ha' hPG hI.2.2.1 hI.2.2.2 hFCG
            hop' hH' hcov' hfin hN hpre
        have hpp : (r.slPostMerge d' ops scale N).program = r'.program := hprog.symm
        -- the old occurrences, along the row
        have hRp : ∃ more, (r.slCupR ops r' d').program = r.slProgram d' ++ more := ⟨more, hmore⟩
        have hRe : ∃ new, (r.slCupR ops r' d').exprs = r.exprs ++ new := by
          show ∃ new', (r.slCupExprs ops r' d').1 = r.exprs ++ new'
          simp only [Record.slCupExprs, slCupWrite, hnew, List.append_assoc]
          exact ⟨_, rfl⟩
        have hfl : 0 < r.faces.length := lt_of_le_of_lt (Nat.zero_le _) (sl_W_lt hde hu ha')
        have hO₁ := Record.slHead_oldOccs (Cat := Cat) hI₀ h hCat hNew hK htr hI.1.covered
          (Record.slGrow_growInv hK hI₀ hon d') hPG hRp hRe hI'.backward hfl (N := r.program.length) le_rfl
        have hO₂ := hPreO hCat hNew hK htr hF hWL hOW x r r' d' hH ha' hfs hPG hFCG hop' hH' hcov' r.program.length
          le_rfl
        have hO₃ := hBoxO x r r' d' N hH ha' hfs hPG hI.2.2.1 hI.2.2.2 hFCG hop' hH' hcov' hN hpre r.program.length
          le_rfl
        have hO₄ := slBoxMerge_oldOccs hCat hNew hK htr hF hWL hOW hBox hFacts x r r' d' N hH ha' hPG hI.2.2.1
          hI.2.2.2 hFCG hop' hH' hcov' hfin hN hpre r.program.length le_rfl
        -- the letters of the record after the merge
        have hab' := hab
        have hIB := Record.slPost_stepInvB ops scale hI₀ h hcnt hRB hab' (Record.slReading₀_keys hI₀ h hFS)
        obtain ⟨mw, hmw⟩ := hIB.pre
        have hOL : Record.OccLetters Cat K (r.slPostMerge d' ops scale N) := by
          refine Record.withState_occLetters _ _ _ hIB.keysNd (fun c hc => ?_) (fun c hc => ?_)
          · have := (hIB.crossLt c hc).2
            rw [hmw, List.length_append]; omega
          · have := (hIB.readLt c hc).2
            rw [hmw, List.length_append]; omega
        refine ⟨hpost, Record.RunRow.of_step ⟨hpp ▸ hprefix, Record.RunSeriesBelow.of_occ hF hI₀.backward
          (hpp ▸ hI'.backward) le_rfl (hpp ▸ hprefix) hI.1.runs hpost
          (Record.occLetters_of hI₀.keysNodup hI₀.treesBelow) hOL (((hO₁.trans hO₂).trans hO₃).trans hO₄)⟩,
          hpp ▸ List.prefix_refl _⟩
    · -- the final digon: both trees closed
      have hs : r.graph.slSide d' = true := hfs hfin
      simp only [ite_true, List.not_mem_nil, false_implies, implies_true, and_true]
      have hcX : r.graph.slClosedX d' = true := by simp [DartCode.slClosedX, hfin]
      have hcY : r.graph.slClosedY d' = true := by simp [DartCode.slClosedY, hs]
      have hly : r'.HoldsContour (r.slParts d').ny.1 := by
        have := hleaf; unfold Record.slLeafTree at this; simpa [hs] using this
      have hhx : r'.HoldsContour (r.slParts d').nx.1 := by
        have := Record.sl_hub_holds ops scale test hop' hfin; unfold Record.slHubTree at this; simpa [hs] using this
      exact ⟨(Record.slX_nodes ops r' h hcX hW hN₀ hhx).mono tree,
        (Record.slY_nodes ops r' h hcY hW (le_trans hN₀ hnx) hly).mono tree⟩
  obtain ⟨⟨hA₂, hA₃⟩, hss⟩ := hmid
  have hAll := hA₁.append (hA₂.append (hA₃.append hA₄))
  refine ⟨hprefix, [r.slPreBox ops r' d'] ++
    (if r.graph.slFinal d' then [] else
      [r.slPostMerge d' ops scale ((test (r.graph.slSide d', r.slLeafTree d', r.slProgram d')).getD 0)]),
    fun s hs => ?_, fun q hq hq' hcd => ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨hpre, hrowPre, List.prefix_refl _⟩
    · exact hss s hs
  · obtain ⟨L, hU, hL⟩ := hAll q hq hq' hcd
    exact .inl ⟨L, hU, hL⟩

end Move

section Route

open SymPlGH.Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **At the matrix of the datum the shaded doubled leaf writes every node for consecutive items** (Lemma 14.39 (b),
along the run of Lemma 14.23). -/
theorem concrete_slNodes (W : RouteWireSystem X) :
    MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedLeaf (concreteOp X W Cp.tagPeriod .shadedLeaf) :=
  shadedLeafOp_moveSpecNodes_of (concrete_slMove X Cp W) ((section14ConcreteParts_of X Cp W).plus .shadedLeaf)
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concrete_slPreBoxRow X Cp W)
    (slPreBoxOccs_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar)
    (concrete_slBoxOccs X Cp W) (concrete_slBoxStage X Cp W)
    (slBoxedMergeFacts_holds (kitLaws W (routeBlocks X))
      (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
      (slBoxedTracksNonfinal_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X)
        (routeBlocks X).letters (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W)
        dispScalar))
    (slPostSteps_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar)

end Route

end SymPlGH.Paper.Section14Record
