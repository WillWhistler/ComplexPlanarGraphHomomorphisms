module

public import SymPlGH.Paper.Section14RecordAssemblyFinalPlus
public import SymPlGH.Paper.Section14RecordAssemblyConcreteEntranceCover
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBNodeShape
public import SymPlGH.Paper.Section14RecordRunFoldCoverNodeShape

/-!
# The node shape of the readout leaves along the run at the matrix of the datum (Lemma 14.23, Lemma 14.40)

At the matrix of the datum the entrance has readout leaves of the node shape (`concreteEntrance_coverSpecN`), and
each of the five moves keeps it (`concrete_m2NodeShape`, `concrete_sbNodeShape`, `concrete_ubNodeShape`,
`concrete_slNodeShape`, `concrete_wlpNodeShape`); with the invariant of the expansion, the cover of the faces and the
split readout leaves, every move keeps the four (`MoveSpecPlusCoverN`): `concrete_m2PlusN`, `concrete_sbPlusN`,
`concrete_ubPlusN`, `concrete_wlpPlusN`, and for the shaded doubled leaf `concrete_slPlus`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- An entrance covering its faces, with split readout leaves of the node shape. -/
theorem EntranceCoverSpec.withNodeShape {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
    {D : FramedProductData P R} {K : RecordKit} {Pd : PlusData} {Cat : PlusCatalogue Pd}
    {entrance : Input D → Record} (h : EntranceCoverSpec D K Cat entrance)
    (hN : ∀ x, (entrance x).ReadoutsNodeShape) : EntranceCoverSpecN D K Cat entrance :=
  fun x => ⟨(h x).1, (h x).2.1, hN x, (h x).2.2⟩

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

/-- **The entrance at the matrix of the datum covers its faces and has split readout leaves of the node shape.** -/
theorem concreteEntrance_coverSpecN {period' : ℕ} (Cp : FramedCyclicPresentation D period')
    (hent : EntranceSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteCat X) (concreteEntrance X Cp)) :
    EntranceCoverSpecN D (recordKit X Cp.tagPeriod) (concreteCat X) (concreteEntrance X Cp) :=
  (concreteEntrance_coverSpec X Cp hent).withNodeShape fun x =>
    entranceWithForms_readoutsNodeShape (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x)
      (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) _

/-- **The contraction keeps the node shape** at the matrix of the datum. -/
theorem concrete_m2NodeShape (W : RouteWireSystem X) :
    MoveSpecNodeShape (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .contraction (m2Op (concreteFormOps X r)) :=
  m2Op_moveSpecNodeShape D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) (concreteFormOps X r) (concreteFormOps_rotInv X r) (recordKit_dim X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
    (recordKit_bank_letters X r) (recordKit_detachedLocal X r)

/-- **The shaded bigon keeps the node shape** at the matrix of the datum. -/
theorem concrete_sbNodeShape :
    MoveSpecNodeShape (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedBigon (fun r₀ d => some (r₀.sbF d (concreteFormOps X r))) :=
  sbF_moveSpecNodeShape D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X r)

/-- **The shaded doubled leaf keeps the node shape** at the matrix of the datum. -/
theorem concrete_slNodeShape (W : RouteWireSystem X) :
    MoveSpecNodeShape (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedLeaf (shadedLeafOp (concreteFormOps X r) (routeTest W) dispScalar) :=
  sl_moveSpecNodeShape D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar

/-- **The unshaded doubled leaf keeps the node shape** at the matrix of the datum. -/
theorem concrete_wlpNodeShape (W : RouteWireSystem X) :
    MoveSpecNodeShape (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedLeaf
      (wlpOp (concreteFormOps X r) (leafEmission (concreteFormOps X r) vacScalar routeDecoder) normRec) :=
  wlpOp_moveSpecNodeShape D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X r)
    (leafEmission (concreteFormOps X r) vacScalar routeDecoder)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X r)
    (concrete_wlpClearSpec X r) (wlpTermSpec_route X r W) (kitLaws W (routeBlocks X))
    (concrete_wlpResidualNodeShape X r (concreteCat X) W)

/-- **The unshaded bigon keeps the node shape** at the matrix of the datum. -/
theorem concrete_ubNodeShape (W : RouteWireSystem X) :
    MoveSpecNodeShape (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedBigon
      (ubOp (Record.wbClearRec (concreteFormOps X r))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i
          (Record.visitRec (concreteFormOps X r) v i).mergeCloseRoot (concreteFormOps X r) i (v.hasQ i))
        normRec) :=
  ubOp_moveSpecNodeShape (D := D) (Cat := concreteCat X) (vac := (routeBanks X).vac)
    (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
    (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac)
    (clear := Record.wbClearRec (concreteFormOps X r)) (vacR := Record.vacRec (concreteFormOps X r))
    (visitR := Record.visitRec (concreteFormOps X r))
    (mergeR := fun vis r₀ i => r₀.mergeCloseRoot (concreteFormOps X r) i vis) (normRec := normRec)
    (ops₀ := concreteFormOps X r)
    (hclear := wbClearSpec_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
    (hdf := wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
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
    (hmerR := wbMergeReadouts_mergeCloseRoot _)
    (hclearN := wbClearNodeShape_rec _ (recordKit_detachedLocal X r))
    (hvacN := wbVacNodeShape_vacRec _ _ _ (concreteFormOps X r))
    (hvisN := wbVisitNodeShape_visitRec _ _ _ (concreteFormOps X r))
    (hmerN := wbMergeNodeShape_mergeCloseRoot _) (hnormN := normRecNodeShape_normRec)

/-! ## The four together -/

/-- **The contraction keeps the four** at the matrix of the datum. -/
theorem concrete_m2PlusN (W : RouteWireSystem X)
    (hFo : M2RotForms (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r)) :
    MoveSpecPlusCoverN (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .contraction (m2Op (concreteFormOps X r)) :=
  moveSpecPlusCoverN_of _ _ _ _ _ _ _ (concrete_m2Plus W hFo) (concrete_m2NodeShape W)

/-- **The shaded bigon keeps the four** at the matrix of the datum. -/
theorem concrete_sbPlusN (W : RouteWireSystem X)
    (hMS : MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .shadedBigon (fun r₀ d => some (r₀.sbF d (concreteFormOps X r))))
    (hR : SbRunsPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r))
    (hFo : SbFormsPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r))
    (hC : SbCoverPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r)) :
    MoveSpecPlusCoverN (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedBigon (fun r₀ d => some (r₀.sbF d (concreteFormOps X r))) :=
  moveSpecPlusCoverN_of _ _ _ _ _ _ _ (concrete_sbPlus W hMS hR hFo hC) concrete_sbNodeShape

/-- **The unshaded doubled leaf keeps the four** at the matrix of the datum. -/
theorem concrete_wlpPlusN (W : RouteWireSystem X)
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
    MoveSpecPlusCoverN (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedLeaf
      (wlpOp (concreteFormOps X r) (leafEmission (concreteFormOps X r) vacScalar routeDecoder) normRec) :=
  moveSpecPlusCoverN_of _ _ _ _ _ _ _
    (concrete_wlpPlus W hclearP hstepP hclearC hstepC hresP hresC hresR) (concrete_wlpNodeShape W)

/-- **The unshaded bigon keeps the four** at the matrix of the datum. -/
theorem concrete_ubPlusN (W : RouteWireSystem X)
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
      PlusInv (concreteCat X) (recordKit X r) r₀ ∧ FaceCover (concreteCat X) (recordKit X r) r₀ →
      Record.GatherRunsAt (concreteCat X) (recordKit X r) (r₀.mergeOp i vis (concreteFormOps X r))) :
    MoveSpecPlusCoverN (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedBigon
      (ubOp (Record.wbClearRec (concreteFormOps X r))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i
          (Record.visitRec (concreteFormOps X r) v i).mergeCloseRoot (concreteFormOps X r) i (v.hasQ i))
        normRec) :=
  moveSpecPlusCoverN_of _ _ _ _ _ _ _ (concrete_ubPlus W hclearP hvacP hvisP hGA) (concrete_ubNodeShape W)

end Route

end SymPlGH.Paper.Section14Record
