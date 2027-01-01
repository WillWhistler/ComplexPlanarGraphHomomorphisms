module

public import SymPlGH.Paper.Section14RecordWiringShadedLeafBox
public import SymPlGH.Paper.Section14RecordWiringShadedLeafFinal
public import SymPlGH.Paper.Section14RecordWiringShadedLeafPreBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostStepsHold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeFactsHold

/-!
# The shaded doubled leaf at the matrix of the datum is a row of steps of the wiring record (Lemma 14.39 (b), (d),
along the run of Lemma 14.23)

At the matrix of the datum the shaded doubled leaf is one step of the wiring record (`concrete_slSeries`): it is a
move of the run keeping the invariant of the expansion (`concrete_slMove`, `Section14ConcreteParts.plus`), and the
old nodes occur after it only where they occurred before it (`slOldOccs_of`), along the row of the move: the row up
to the record before the box (`slPreBoxOccs_holds`), the box (`concrete_slBoxOccs`), away from the final digon the
merge and the normal form of the hub, and in the final digon the box of the leaf, the retirements and the box of the
hub (`concrete_slBoxFinalOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period') (W : RouteWireSystem X)

/-- **The box of the closed tree of the leaf at the matrix of the datum: the old nodes occur only where they
occurred** (`slBoxOccs_holds`, with the ports of the box, the chains of the nodes from the cutoff on and the facts of
the record with the cups absorbed, as for `concrete_slBoxStage`). -/
theorem concrete_slBoxOccs :
    SLBoxOccs D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slBoxOccs_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters) (closedPlane (routeBlocks X))
    (slBoxPortsAt_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
      (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters))
    (slTreeBoxedChains_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (kitLaws W (routeBlocks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X))
    (slUncuppedTyped_of D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)))
    (slUncuppedBoxExp_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
      (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters) (plusCatalogue_lettersSpelled X))
    (slUncuppedTgtLen_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
      (closedPlane (routeBlocks X)) (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
      (plusCatalogue_lettersSpelled X))

/-- **The final digon at the matrix of the datum: the old nodes occur only where they occurred**
(`slBoxFinalOccs_of`). -/
theorem concrete_slBoxFinalOccs :
    SLBoxFinalOccs D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slBoxFinalOccs_of (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X Cp.tagPeriod)
    (recordKit_bank_letters X Cp.tagPeriod) (concrete_slBoxStage X Cp W) (concrete_slBoxOccs X Cp W)
    (concrete_slBoxedFactsFinal X Cp W) slHubKeys_of
    (slHubBoxAt_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (kitLaws W (routeBlocks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X Cp.tagPeriod)
      (recordKit_bank_letters X Cp.tagPeriod) (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X))
    (concrete_slHubFactsFinal X Cp W)

/-- **At the matrix of the datum the shaded doubled leaf is a row of steps of the wiring record** (Lemma 14.39 (b),
(d), along the run of Lemma 14.23). -/
theorem concrete_slSeries :
    MoveSpecSeries (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedLeaf (concreteOp X W Cp.tagPeriod .shadedLeaf) :=
  shadedLeafOp_moveSpecSeries_of (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) (concrete_slMove X Cp W)
    ((section14ConcreteParts_of X Cp W).plus .shadedLeaf)
    (slOldOccs_of (concrete_slMove X Cp W) ((section14ConcreteParts_of X Cp W).plus .shadedLeaf)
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
      (concrete_slBoxFinalOccs X Cp W))

end Route

end SymPlGH.Paper.Section14Record
