module

public import SymPlGH.Paper.Section14RecordWiringShadedHead
public import SymPlGH.Paper.Section14RecordWiringShadedLeft
public import SymPlGH.Paper.Section14RecordWiringShadedMerge
public import SymPlGH.Paper.Section14RecordWiringShadedPost
public import SymPlGH.Paper.Section14RecordWiringSeriesOcc
public import SymPlGH.Paper.Section14RecordWiringSeries
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsHolds
public import SymPlGH.Paper.Section14RecordAssemblyFinalPlus
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# The shaded bigon is a step of the wiring record (Lemma 14.39 (b), (d))

At a record of the run where the shaded bigon applies, the row of the move (the head, the left side, the merge and the
normal forms) sends every occurrence of a node of the program before the move back to an occurrence of the same letter
before it (`Record.sbF_oldOccs`). The move writes its program after that of the record and keeps the runs of the
diagram, so it acts on the runs in series below the program before it: it is one step of the wiring record
(`sbRunsStep_holds`), and the shaded bigon on records is a row of steps (`sbF_moveSpecSeries_of`), at the matrix of
the datum too (`concrete_sbSeries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.TwoSorted

variable {Pd : PlusData}

set_option maxHeartbeats 1000000 in
/-- **The shaded bigon sends the old occurrences back**: every occurrence of a node of the program before the move,
after the move, has an occurrence of the same letter before it. -/
theorem Record.sbF_oldOccs {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit}
    {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hf : SbFacts Kt K letters decs PM r nm st) (hA : Applies r .shadedBigon d)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) :
    Record.OldOccs Cat K r.program.length r (r.sbF d ops) := by
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts hf hA
  have hI := h.run
  have hsh := h.shape
  have hFS := h.faceShape
  have hfs := h.forms
  have hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d := ⟨h.R₁, h.R₂⟩
  -- the head
  obtain ⟨hHead, F⟩ := Record.sbHead_links ops hI hsh hfs hFS hCat hNew hK htr hRF hcovF hP hFC
  have O₁ := Record.sbHead_oldOccs ops hI hsh hfs hFS hCat hNew hK htr hRF hcovF hP hFC
  have W₁ : PlusRunInvW Cat K (r.sbRrE d ops) := plusRunInvW_of_links (rs := [r.sbR d ops, r.sbRr d ops, r.sbRrE d ops]) hP.runs hHead
  -- the left side
  obtain ⟨rs₁, ta₁, x₀, hch₁, O₂, st₀⟩ :=
    Record.sbLeft_start_occs ops hI hsh hR hfs hFS hCat hNew hK hF hRF hcovF hP hWL hOW F
  have W₂ := plusRunInvW_of_links W₁ hch₁
  obtain ⟨rs₂, hch₂, O₃, stL⟩ := Record.LeftState.run_occs ops hI hsh hR hfs hFS hF hK hRF (hWL _) (hOW _)
    _ _ _ _ _ _ _ _ _ st₀
  have key : leftKeysAt (2 * r.sbKeyBound + 1 + 0) (leftNodes (r.sbParts d).sI.2 (r.sbJI d)).1.length =
      r.sbLeftKeys d := by
    simp [leftKeysAt, Record.sbLeftKeys]; rfl
  rw [key, List.nil_append, List.nil_append] at stL
  obtain ⟨rs₃, -, -, O₄, -, -⟩ := Record.LeftState.finish_occs ops hI hsh hR hfs hFS (hWL _) (hOW _) stL
  have Opre : Record.OldOccs Cat K r.program.length r (r.sbPreMerge d ops) :=
    O₁.trans ((O₂ W₁).trans ((O₃ W₂).trans O₄))
  -- the merge
  obtain ⟨rs, hch, hl, -, -⟩ :=
    Record.sbPreMerge_runs ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hpre := plusRunInvW_of_links hP.runs hch
  rw [hl] at hpre
  obtain ⟨tB, tD, htB, htD, hcu, hcrl, hfc, hkX⟩ :=
    Record.sbPreMerge_facts ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
    rw [Record.sbRrE_faces, List.length_map]
  have hwt : (r.sbPreMerge d ops).WellTyped K :=
    wellTyped_congr_wlp (r := r.sbRrE d ops) rfl rfl (Record.sbRrE_wellTyped ops hRF.typed)
  have hblk := h.blocks
  have hNsb : r.program.length ≤ (r.sb d).program.length := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    rw [hm]; simp
  have O₅ := Record.sbMerge_oldOccs_post r d ops hI hfs hFS hsh hCat hNew hK hP.covered htr (hWL _) (hOW _)
    hwt hcovF hF hRF.backward hlen hblk htB htD hcu hcrl hfc hkX hNsb hpre
  -- the normal forms
  have hab := Record.sbMerge_absentAbove r d ops hI hfs hFS hsh hCat hNew hK hP.covered (hWL _) (hOW _) hwt hcovF hF
    hRF.backward hlen hblk
  have hNL : r.program.length ≤ (r.sbParts d).sLL.2.length := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_sLL_spec hI d
    rw [hm]; simp
  have O₆ := Record.sbPost_oldOccs ops hI hsh hFS hCat hNew hK hF hP.covered hRF.backward h.preFaces_pieces
    h.merged_pieces h.preFaces_stubsUnread hab hNL
  exact Opre.trans (O₅.trans O₆)

set_option maxHeartbeats 1000000 in
/-- **The shaded bigon is a step of the wiring record** (Lemma 14.39 (b), (d)): it writes its program after that of
the record and acts on the runs in series below the program before it. -/
theorem sbRunsStep_holds {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit}
    {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hf : SbFacts Kt K letters decs PM r nm st) (hA : Applies r .shadedBigon d)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) :
    Record.RunStep Cat K r (r.sbF d ops) := by
  have hI : RunInv K r := hf.2.2.2.1
  have hfs : r.FormsSound K Kt := hf.2.2.2.2.1
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts hf hA
  have hW : PlusRunInvW Cat K (r.sbF d ops) := by
    have hsh := h.shape
    have hFS := h.faceShape
    have hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d :=
      ⟨h.R₁, h.R₂⟩
    obtain ⟨rs, hch, hl, -, -⟩ :=
      Record.sbPreMerge_runs ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
    have hpre := plusRunInvW_of_links hP.runs hch
    rw [hl] at hpre
    obtain ⟨tB, tD, htB, htD, hcu, hcrl, hfc, hkX⟩ :=
      Record.sbPreMerge_facts ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
    have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
      rw [Record.sbRrE_faces, List.length_map]
    have hwt : (r.sbPreMerge d ops).WellTyped K :=
      wellTyped_congr_wlp (r := r.sbRrE d ops) rfl rfl (Record.sbRrE_wellTyped ops hRF.typed)
    have hblk := h.blocks
    have hpost := Record.sbMerge_plusRunInvW_post r d ops hI hfs hFS hsh hCat hNew hK hP.covered htr (hWL _)
      (hOW _) hwt hcovF hF hRF.backward hlen hblk htB htD hcu hcrl hfc hkX hpre
    have hab := Record.sbMerge_absentAbove r d ops hI hfs hFS hsh hCat hNew hK hP.covered (hWL _) (hOW _) hwt
      hcovF hF hRF.backward hlen hblk
    exact Record.sbPost_plusRunInvW ops hI hsh hFS hCat hNew hK hF hP.covered hRF.backward h.preFaces_pieces
      h.merged_pieces h.preFaces_stubsUnread hab hpost
  obtain ⟨more, hmore⟩ := (Record.sb_extends_sbF (Cat := Cat) ops hI hfs h.faceShape).program
  have hpre : r.program <+: (r.sbF d ops).program := ⟨more, hmore.symm⟩
  exact Record.RunStep.of_below hpre
    (Record.RunSeriesBelow.of_occ hF hI.backward hRF.backward le_rfl hpre hP.runs hW
      (Record.occLetters_of hI.keysNodup hI.treesBelow) (Record.occLetters_of hRF.keysNodup hRF.treesBelow)
      (Record.sbF_oldOccs ops st r nm d hf hA hF htr hCat hNew hK hWL hOW hRF hcovF hP hFC))

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The shaded bigon on records is a row of steps of the wiring record** (Lemma 14.39 (b), (d)): at a record of the
run keeping the invariant of the expansion and the cover of its faces, where the shaded bigon applies, the record after
the move is reached by one step. -/
theorem sbF_moveSpecSeries_of (hMS : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)))
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    MoveSpecSeries Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH hA hI4 _ _ r' hop
  simp only [Option.some.injEq] at hop
  subst hop
  have hI' := sbF_runInv D K Kt letters decs PM ops hMS hH hA
  obtain ⟨nm, Dt, _, _, st, facts, hFS⟩ := sbFacts_of_holds D K Kt letters decs PM hH hA
  have hcov' : Record.Covered Cat K (r.sbF d ops) :=
    Record.sbF_covered ops hCat hK hrc hgc hbank facts.2.2.2.1 facts.2.2.2.2.2
      (fun fm hfm => ⟨fun b hb => (facts.2.2.2.1.formsInBanks fm hfm).1 b hb,
        fun b hb => (facts.2.2.2.1.formsInBanks fm hfm).2 b hb⟩) hI4.1.covered hFS
  exact Record.RunRow.of_step
    (sbRunsStep_holds ops st r nm d facts hA hF htr hCat hNew hK hWL hOW hI' hcov' hI4.1 hI4.2.1)

end Move

section Route

open SymPlGH.Record SymPlGH.Source SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **At the matrix of the datum the shaded bigon is a row of steps of the wiring record** (Lemma 14.39 (b), (d),
along the run of Lemma 14.23). -/
theorem concrete_sbSeries (W : RouteWireSystem X) :
    MoveSpecSeries (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedBigon (concreteOp X W Cp.tagPeriod .shadedBigon) :=
  sbF_moveSpecSeries_of D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (concrete_sbMove X Cp W)
    (concreteCat_rotCovered' X Cp.tagPeriod) concreteCat_gatherCovered' (recordKit_bank_letters X Cp.tagPeriod)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)) (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
    (recordKit_detachedLocal X Cp.tagPeriod) (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
