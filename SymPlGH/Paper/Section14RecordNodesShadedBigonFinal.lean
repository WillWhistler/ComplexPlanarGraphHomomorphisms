module

public import SymPlGH.Paper.Section14RecordNodesShadedBigonNear

/-!
# The shaded bigon writes every node for consecutive items (Lemma 14.39 (b))

At a record of the run where the shaded bigon applies, every concatenation and every dual that the move writes is
written for items consecutive in a round of the record before it, of the record before the juxtaposition, or of the
record after the merge (`Record.sbF_nodesConsecutive`); so the shaded bigon on records writes every node for
consecutive items (`sbF_moveSpecNodes_of`), at the matrix of the datum too (`concrete_sbNodes`). Every side of every
crossing of a record denoting a state is read in an entry of a reading (`Record.crossSides_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.TwoSorted SymPlGH.Paper.Section14OpenUnmarked

mutual
/-- The far side of a crossing of a tree stands in its contour. -/
theorem RTree.far_mem_citems : ∀ t : RTree, ∀ c ∈ t.crossT,
    (Sum.inl (⟨c.1, some true, c.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ t.citems
  | .equality cs, c, hc => RForest.far_mem_citems cs c hc
  | .crossing key p inv t, c, hc => by
    simp only [RTree.crossT, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [RTree.citems]
    · simp only [RTree.citems, List.mem_cons, List.mem_append]
      exact .inr (.inl (RTree.far_mem_citems t c hc))
  | .readout _ _ _ _, c, hc => by simp [RTree.crossT] at hc
  | .corner _, c, hc => by simp [RTree.crossT] at hc
theorem RForest.far_mem_citems : ∀ cs : RForest, ∀ c ∈ cs.crossT,
    (Sum.inl (⟨c.1, some true, c.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ cs.citems
  | .nil, c, hc => by simp [RForest.crossT] at hc
  | .cons t rest, c, hc => by
    simp only [RForest.crossT, List.mem_append] at hc
    simp only [RForest.citems, List.mem_append]
    rcases hc with hc | hc
    · exact .inl (RTree.far_mem_citems t c hc)
    · exact .inr (RForest.far_mem_citems rest c hc)
end

/-- **Every side of every crossing of a record denoting a state is read in an entry of a reading.** -/
theorem Record.crossSides_read {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st)
    (hu : UInv Kt letters decs PM st) (hng : NoGhost st) (hs : StageInv K letters r) :
    ∀ t ∈ r.trees, ∀ c ∈ t.crossT, ∀ s : Bool, ∃ f ∈ r.faces, ∃ e ∈ f.2.1, (⟨c.1, some s, c.2.1⟩ : RItem) ∈ e := by
  intro t ht c hc s
  have hm : (Sum.inl (⟨c.1, some s, c.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ t.citems := by
    cases s
    · exact RTree.near_mem_citems t c hc
    · exact RTree.far_mem_citems t c hc
  have hm' : (⟨c.1, some s, c.2.1⟩ : RItem) ∈ (contourRuns t.citems).flatten := by
    rw [← filterMap_left_runs]; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  obtain ⟨G, hG, hiG⟩ := List.mem_flatten.mp hm'
  obtain ⟨f, hf, its, hits, hGi⟩ := runs_in_entries hd hu hng hs t ht G hG (List.ne_nil_of_mem hiG)
  exact ⟨f, hf, its, hits, hGi.subset hiG⟩

variable {Pd : PlusData}

set_option maxHeartbeats 1000000 in
/-- **The shaded bigon writes every node for consecutive items** (Lemma 14.39 (b)). -/
theorem Record.sbF_nodesConsecutive {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit}
    {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hf : SbFacts Kt K letters decs PM r nm st) (hA : Applies r .shadedBigon d)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) :
    Record.NodesConsecutive Cat K r (r.sbF d ops) := by
  refine Record.sbF_nodesConsecutive_of ops st r nm d hf hA hF htr hCat hNew hK hWL hOW hRF hcovF hP hFC ?_
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts hf hA
  have hI := h.run
  have hsh := h.shape
  have hFS := h.faceShape
  have hfs := h.forms
  have hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d := ⟨h.R₁, h.R₂⟩
  obtain ⟨hden, hu, hcl, hrun, -, hon⟩ := hf
  obtain ⟨e', hde⟩ := hden.exists_e
  have hcovr := Record.crossSides_read hde hu hcl.1 (hrun.stageInv hon)
  have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
    rw [Record.sbRrE_faces, List.length_map]
  have hwt : (r.sbPreMerge d ops).WellTyped K :=
    wellTyped_congr_wlp (r := r.sbRrE d ops) rfl rfl (Record.sbRrE_wellTyped ops hRF.typed)
  have hab := Record.sbMerge_absentAbove r d ops hI hfs hFS hsh hCat hNew hK hP.covered (hWL _) (hOW _) hwt hcovF hF
    hRF.backward hlen h.blocks
  exact Record.sbPost_nodes ops hI hsh hFS hCat hNew hK hF hP.covered hRF.backward h.preFaces_pieces
    h.merged_pieces h.preFaces_stubsUnread hab (Record.sbPostMerge_nearCov ops hI hsh hFS hR hcovr)

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The shaded bigon on records writes every node for consecutive items** (Lemma 14.39 (b)): at a record of the run
keeping the invariant of the expansion and the cover of its faces, where the shaded bigon applies. -/
theorem sbF_moveSpecNodes_of (hMS : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)))
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    MoveSpecNodes Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH hA hI4 _ _ r' hop
  simp only [Option.some.injEq] at hop
  subst hop
  have hI' := sbF_runInv D K Kt letters decs PM ops hMS hH hA
  obtain ⟨nm, Dt, _, _, st, facts, hFS⟩ := sbFacts_of_holds D K Kt letters decs PM hH hA
  have hcov' : Record.Covered Cat K (r.sbF d ops) :=
    Record.sbF_covered ops hCat hK hrc hgc hbank facts.2.2.2.1 facts.2.2.2.2.2
      (fun fm hfm => ⟨fun b hb => (facts.2.2.2.1.formsInBanks fm hfm).1 b hb,
        fun b hb => (facts.2.2.2.1.formsInBanks fm hfm).2 b hb⟩) hI4.1.covered hFS
  exact Record.sbF_nodesConsecutive ops st r nm d facts hA hF htr hCat hNew hK hWL hOW hI' hcov' hI4.1 hI4.2.1

end Move

section Route

open SymPlGH.Record SymPlGH.Source SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **At the matrix of the datum the shaded bigon writes every node for consecutive items** (Lemma 14.39 (b), along
the run of Lemma 14.23). -/
theorem concrete_sbNodes (W : RouteWireSystem X) :
    MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedBigon (concreteOp X W Cp.tagPeriod .shadedBigon) :=
  sbF_moveSpecNodes_of D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (concrete_sbMove X Cp W)
    (concreteCat_rotCovered' X Cp.tagPeriod) concreteCat_gatherCovered' (recordKit_bank_letters X Cp.tagPeriod)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)) (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
    (recordKit_detachedLocal X Cp.tagPeriod) (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
