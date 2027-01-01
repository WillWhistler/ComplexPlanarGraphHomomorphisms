module

public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Plus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Cover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewAgree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCupCoverHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRunsClose
public import SymPlGH.Paper.Section14RecordMoveWBClearSpec
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWB
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedReadoutsSplit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMoveCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePlusCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoveredOp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMove
public import SymPlGH.Paper.Section14RecordPlusRunsGatherCoveredConcrete
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordShadedLeafRouteBoxes
public import SymPlGH.Paper.Section14RecordProgramRouteTest
public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeSpec
public import SymPlGH.Paper.Section14RecordMoveWBOneTerm
public import SymPlGH.Paper.Section14RecordMoveWBClearDiskFactsStrip
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBClearReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReadouts
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClear
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNodeShape

/-!
# The invariant of the expansion kept by the five moves at the matrix of the datum

At the matrix of the datum each of the five moves keeps the invariant of the expansion, the cover of the faces and
the split readout leaves (`MoveSpecPlusCover`), from the stages of the move that are proper to the expansion:
* the contraction (`concrete_m2Plus`): the forms after the rotation of the content;
* the shaded bigon (`concrete_sbPlus`): the move itself, the runs, the forms and the cover of its stages;
* the unshaded bigon (`concrete_ubPlus`): the clearing, its stages on the expansion (the clearing, the vacuum step and
  the host visit) and the rotation runs and gather runs of the merge;
* the shaded leaf (`concrete_slPlus`): the box form of the test at the route, the nodes of the output of the box of
  the leaf, and the runs, the forms and the cover of its stages; it keeps the node shape of the readout leaves too
  (`MoveSpecPlusCoverN`);
* the unshaded doubled leaf (`concrete_wlpPlus`): the clearing, the step and the residual on the expansion.
The facts of the catalogue, of the kit and of the operations on forms at the matrix of the datum are supplied here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- The gathered forms covered by the catalogue along an equality of the banks of the operations on forms. -/
theorem PlusCatalogue.gatherCovered_cast {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit}
    {letters : List ℕ} {Gen : NVal → Prop} {b b' : Bool → ℕ → Prop} (e : b = b') {ops : KitFormOps K Kt letters b Gen}
    (h : Cat.GatherCovered K ops) : Cat.GatherCovered K (e ▸ ops) := by
  subst e
  exact h

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}

/-- **The gathered forms of the operations of the kit on forms are covered by the catalogue.** -/
theorem concreteCat_gatherCovered' : (concreteCat X).GatherCovered (recordKit X r) (concreteFormOps X r) :=
  PlusCatalogue.gatherCovered_cast _ (concreteCat_gatherCovered X r)

/-- **The contraction keeps the invariant of the expansion and the cover of the faces** at the matrix of the datum
(Lemma 14.8 with Lemma 14.23). -/
theorem concrete_m2Plus (W : RouteWireSystem X)
    (hFo : M2RotForms (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r)) :
    MoveSpecPlusCover (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .contraction (m2Op (concreteFormOps X r)) :=
  m2Op_moveSpecPlusCover (D := D) (ops := concreteFormOps X r) (hrot := concreteFormOps_rotInv X r)
    (laws := kitLaws W (routeBlocks X)) (hdim := recordKit_dim X r)
    (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩) (MC := recordKit_mapClosure X r)
    (hbank := recordKit_bank_letters X r) (hrc := concreteCat_rotCovered' X r)
    (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
    (hWL := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (hOW := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (hFo := hFo)
    (hRotC := m2RotCover_holds _ _ _ _ _ _ _) (hSub := m2SubdivPlus_holds _ _ _ _ _ _ _)
    (hc := m2Op_moveSpecCover_of (D := D) (ops := concreteFormOps X r) (hrot := concreteFormOps_rotInv X r)
      (laws := kitLaws W (routeBlocks X)) (hdim := recordKit_dim X r)
      (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩) (MC := recordKit_mapClosure X r)
      (hbank := recordKit_bank_letters X r) (hrc := concreteCat_rotCovered' X r)
      (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
      (hWL := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (hOW := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (hView := m2ViewAgree _ _ _ _ _ _)
      (hRot := m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _) hFo)
      (hRotC := m2RotCover_holds _ _ _ _ _ _ _) (hSub := m2SubdivPlus_holds _ _ _ _ _ _ _)
      (hSubC := m2SubdivCover_holds _ _ _ _ _ _ _))

/-- **The shaded bigon keeps the invariant of the expansion and the cover of the faces** at the matrix of the datum
(Lemma 14.9 with Lemma 14.23). -/
theorem concrete_sbPlus (W : RouteWireSystem X)
    (hMS : MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .shadedBigon (fun r₀ d => some (r₀.sbF d (concreteFormOps X r))))
    (hR : SbRunsPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r))
    (hFo : SbFormsPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r))
    (hC : SbCoverPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r)) :
    MoveSpecPlusCover (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedBigon (fun r₀ d => some (r₀.sbF d (concreteFormOps X r))) :=
  sbF_moveSpecPlusCover_of_stages (D := D) (ops := concreteFormOps X r) (hMS := hMS)
    (hrc := concreteCat_rotCovered' X r) (hgc := concreteCat_gatherCovered') (hrot := concreteFormOps_rotInv X r)
    (laws := kitLaws W (routeBlocks X)) (hdim := recordKit_dim X r)
    (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩) (MC := recordKit_mapClosure X r)
    (hbank := recordKit_bank_letters X r) (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
    (hWL := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (hOW := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (hR := hR) (hFo := hFo) (hC := hC)

/-- **The shaded leaf keeps the invariant of the expansion, the cover of the faces, the split readout leaves and their
node shape** at the matrix of the datum (Lemma 14.11 with Lemmas 14.22 and 14.23). -/
theorem concrete_slPlus (W : RouteWireSystem X)
    (hBF : DetachedBoxForm (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (routeTest W)
      dispScalar)
    (hcf : ∀ (r₀ : Record) (d : ℕ), RunInv (recordKit X r) r₀ → ∀ x ∈ r₀.slCfine d, x.1 < (r₀.slProgram d).length)
    (hRuns : SLRunsPlus D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar)
    (hForms : SLFormsPlus D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar)
    (hCover : SLCoverPlus D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar) :
    MoveSpecPlusCoverN (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedLeaf (shadedLeafOp (concreteFormOps X r) (routeTest W) dispScalar) :=
  shadedLeafOp_moveSpecPlusCoverN_of (D := D) (ops := concreteFormOps X r)
    (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
    (hCov := slCoveredPlus_of (D := D) (PM := concretePM X) (test := routeTest W) (scale := dispScalar)
      (ops := concreteFormOps X r) (laws := kitLaws W (routeBlocks X))
      (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
      (hrc := concreteCat_rotCovered' X r) (hFC := concreteCat_formsCovered X r)
      (hbl := recordKit_bank_letters X r) (hBC := concreteCat_boxCovered X r) (hBF := hBF) (hcf := hcf))
    (hRuns := hRuns) (hForms := hForms) (hCover := hCover)
    (hRS := sl_moveSpecReadouts (D := D) (Cat := concreteCat X) (decs := (routeBlocks X).decs) (PM := concretePM X)
      (ops := concreteFormOps X r) (test := routeTest W) (scale := dispScalar))
    (hNS := sl_moveSpecNodeShape D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar)

/-- **The unshaded doubled leaf keeps the invariant of the expansion and the cover of the faces** at the matrix of the
datum (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpPlus (W : RouteWireSystem X)
    (hclearP : WLPClearPlusF (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X))
    (hstepP : WLPStepPlusF (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r) (leafEmission (concreteFormOps X r) vacScalar routeDecoder))
    (hclearC : WLPClearCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X))
    (hstepC : WLPStepCoverF (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r)
      (leafEmission (concreteFormOps X r) vacScalar routeDecoder))
    (hresP : WLPResidualPlusF D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r)
      (leafEmission (concreteFormOps X r) vacScalar routeDecoder))
    (hresC : WLPResidualCoverF D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r)
      (leafEmission (concreteFormOps X r) vacScalar routeDecoder))
    (hresR : WLPResidualReadouts D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r)
      (leafEmission (concreteFormOps X r) vacScalar routeDecoder)) :
    MoveSpecPlusCover (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedLeaf
      (wlpOp (concreteFormOps X r) (leafEmission (concreteFormOps X r) vacScalar routeDecoder) normRec) :=
  wlpOp_moveSpecPlusCover_of (D := D) (ops := concreteFormOps X r)
    (lk := leafEmission (concreteFormOps X r) vacScalar routeDecoder)
    (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
    (hclear := concrete_wlpClearSpec X r) (hterm := wlpTermSpec_route X r W) (laws := kitLaws W (routeBlocks X))
    (hclearP := hclearP) (hstepP := hstepP) (hclearC := hclearC) (hstepC := hstepC) (hresP := hresP)
    (hresC := hresC)
    (hRS := wlpOp_moveSpecReadouts (D := D) (ops := concreteFormOps X r)
      (lk := leafEmission (concreteFormOps X r) vacScalar routeDecoder)
      (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (hK := recordKit_detachedLocal X r)
      (hclear := concrete_wlpClearSpec X r) (hterm := wlpTermSpec_route X r W) (laws := kitLaws W (routeBlocks X))
      (hresR := hresR))

/-- **The unshaded bigon keeps the invariant of the expansion and the cover of the faces** at the matrix of the datum
(Theorem 14.10 with Lemma 14.23), from the stages of the clearing, the vacuum step and the host visit on the
expansion and the gather runs of the merge. -/
theorem concrete_ubPlus (W : RouteWireSystem X)
    (hclearP : WBClearPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (Record.wbClearRec (concreteFormOps X r)))
    (hvacP : WBVacPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (routeBanks X).vac
      (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (wbTermOf (recordKit X r) (recordKit X r).wire) (Record.vacRec (concreteFormOps X r)))
    (hvisP : WBVisitPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (routeBanks X).vac
      (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (Record.visitRec (concreteFormOps X r)))
    (hGA : ∀ (r₀ : Record) (i : ℕ) (vis : Bool), StageInv (recordKit X r) (routeBlocks X).letters r₀ →
      r₀.FormsSound (recordKit X r) (concreteKt X) → MergeContentShape r₀ i vis → MergeTreeShape r₀ i vis →
      PlusInv (concreteCat X) (recordKit X r) r₀ ∧ FaceCover (concreteCat X) (recordKit X r) r₀ → Record.GatherRunsAt (concreteCat X) (recordKit X r) (r₀.mergeOp i vis (concreteFormOps X r))) :
    MoveSpecPlusCover (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedBigon
      (ubOp (Record.wbClearRec (concreteFormOps X r))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i
          (Record.visitRec (concreteFormOps X r) v i).mergeCloseRoot (concreteFormOps X r) i (v.hasQ i))
        normRec) :=
  ubOp_moveSpecPlusCover (D := D) (Cat := concreteCat X) (vac := (routeBanks X).vac)
    (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
    (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac)
    (clear := Record.wbClearRec (concreteFormOps X r)) (vacR := Record.vacRec (concreteFormOps X r))
    (visitR := Record.visitRec (concreteFormOps X r))
    (mergeR := fun vis r₀ i => r₀.mergeCloseRoot (concreteFormOps X r) i vis) (normRec := normRec)
    (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (ops₀ := concreteFormOps X r)
    (hclear := wbClearSpec_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r)) (hdf := wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
    (hvac := wbVacSpec_holds _ (concreteFormOps_rotInv X r)) (hvis := wbVisitSpec_holds _ (concreteFormOps_rotInv X r))
    (hmer := wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X r)) (hone := wbOneTerm _ _ _ _ _ _ _)
    (hclearR := wbClearRotSpec_holds (concreteFormOps X r) (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
    (hvacR := wbVacRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (hvisR := wbVisitRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (hclean := fun s => clean_clean₃ (concreteKt X) s.strip) (laws := kitLaws W (routeBlocks X))
    (hdimpos := kit_letters_dim_pos (routeBlocks X)) (wl := whiteLaws (routeBanks X))
    (hrot := concreteFormOps_rotInv X r) (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩)
    (hmc := recordKit_mapClosure X r) (hK := recordKit_detachedLocal X r) (hbl := recordKit_bank_letters X r)
    (hbase := fun N _ => recordKit_base_vac X r N) (hclearP := hclearP) (hvacP := hvacP) (hvisP := hvisP)
    (hmerP := wbMergePlusCover_mergeCloseRoot_forms (concreteFormOps X r) (concreteFormOps_rotInv X r)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X r)
      concreteCat_gatherCovered'
      (fun _ _ _ hS hFs hsh ht hSR hP => Record.plusRunInvW_mergeCloseRoot
        (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) (recordKit_dim X r)
        ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (concreteFormOps X r)
        (concreteFormOps_rotInv X r) (recordKit_mapClosure X r) (recordKit_bank_letters X r)
        (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
        (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X r) hS hFs hsh ht hSR hP)
      (plusCatalogue_lettersSpelled X) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
      (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X)) hGA)
    (hnormP := normRecPlusCover_normRec _ _ _ _ _ _)
    (hclearT := fun r₀ i h => TgtGrow.shape (wbClearRec_tgtGrow (concreteFormOps X r) r₀ i) h)
    (hvacT := fun r₀ i h => TgtGrow.shape (vacRec_tgtGrow (concreteFormOps X r) r₀ i) h)
    (hvisT := fun r₀ i h => TgtGrow.shape (visitRec_tgtGrow (concreteFormOps X r) r₀ i) h)
    (hr := ubOp_moveSpecReadouts (D := D) (Cat := concreteCat X) (vac := (routeBanks X).vac)
      (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac)
      (clear := Record.wbClearRec (concreteFormOps X r)) (vacR := Record.vacRec (concreteFormOps X r))
      (visitR := Record.visitRec (concreteFormOps X r))
      (mergeR := fun vis r₀ i => r₀.mergeCloseRoot (concreteFormOps X r) i vis) (normRec := normRec)
      (ops₀ := concreteFormOps X r) (hclear := wbClearSpec_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r)) (hdf := wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
      (hvac := wbVacSpec_holds _ (concreteFormOps_rotInv X r))
      (hvis := wbVisitSpec_holds _ (concreteFormOps_rotInv X r))
      (hmer := wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X r)) (laws := kitLaws W (routeBlocks X))
      (hdimpos := kit_letters_dim_pos (routeBlocks X)) (wl := whiteLaws (routeBanks X))
      (hrot := concreteFormOps_rotInv X r)
      (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩) (hmc := recordKit_mapClosure X r)
      (hK := recordKit_detachedLocal X r) (hbl := recordKit_bank_letters X r)
      (hbase := fun N _ => recordKit_base_vac X r N)
      (hclearR := wbClearReadouts_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
      (hvacR := wbVacReadouts_vacRec _ _ _ (concreteFormOps X r))
      (hvisR := wbVisitReadouts_visitRec _ _ _ (concreteFormOps X r))
      (hmerR := wbMergeReadouts_mergeCloseRoot _) (hnormR := normRecReadouts_normRec))

end Route

end SymPlGH.Paper.Section14Record
