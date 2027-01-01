module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsStaged
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubSteps
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTracksNonfinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubKeysOf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncuppedBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncuppedFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLateChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubBoxAt
public import SymPlGH.Paper.Section14RecordKitClosed
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The runs of the shaded doubled leaf at the matrix of the datum (Lemma 14.9(b), Lemma 14.40)

At the matrix of the datum the record after the shaded doubled leaf keeps the runs of the diagram
(`concrete_slRuns`): the laws of the catalogue and of the kit hold there, so the runs follow from the stages of the
row (`slRunsPlus_of_stages`): the row up to the record before the box (`concrete_slPreBoxRow`); the box
(`concrete_slBoxStage`: the closed tree of the leaf put into the box, with the ports of the box and the chains of the
nodes from the cutoff on, and the box regrouped along its output list); away from the final digon the merge, from the
box, the tracks of the two faces after it (`slBoxedTracksNonfinal_holds`) and the facts of the merge
(`slBoxMergeStage_of`, `slBoxedMergeFacts_holds`); and in the final digon the box of the leaf, the facts of the record
after it (`concrete_slBoxedFactsFinal`), the row of the hub (from the keys around the box of the hub, `slHubKeys_of`,
and the box of the closed tree of the hub, `concrete_slHubTreeBoxed`, `slHubBoxSteps_of`) and the facts of the record
before the last retirement (`concrete_slHubFactsFinal`). These are the clauses of the construction of Lemma 14.23 at
the matrix of the datum that the datum does not supply itself (`section14ConcreteParts_of`).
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

/-- **The facts of the record before the last retirement of the final digon at the matrix of the datum**, from the
cover of its faces (`slHubCoverFinal_holds`). -/
theorem concrete_slHubFactsFinal :
    SLHubFactsFinal D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slHubFactsFinal_of (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
    (recordKit_detachedLocal X Cp.tagPeriod)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (concreteFormOps_rotInv X Cp.tagPeriod)
    (recordKit_mapClosure X Cp.tagPeriod) (recordKit_bank_letters X Cp.tagPeriod)
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters) slHubCoverFinal_holds

/-- **The row up to the record before the box at the matrix of the datum** (`slPreBoxRow_holds`). -/
theorem concrete_slPreBoxRow :
    SLPreBoxRow D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slPreBoxRow_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar

/-- **The box keeps the runs of the diagram at the matrix of the datum**: the closed tree of the leaf put into the box
(`slTreeBoxedStage_of`, with the ports of the box, `slBoxPortsAt_holds`, and the chains of the nodes from the cutoff
on, `slTreeBoxedChains_holds`) and the box regrouped along its output list (`slRegroupStage_holds`). -/
theorem concrete_slBoxStage :
    SLBoxStage D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slBoxStage_of D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
    (closedPlane (routeBlocks X))
    (slTreeBoxedStage_of D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
      (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
      (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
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
        (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)))
    (slRegroupStage_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
      (closedPlane (routeBlocks X))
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
      (slUncuppedFreshKey_of D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
        (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar)
      (slCoarsePorts_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
        (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
        (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
        (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
        (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
        (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
        (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters) (plusCatalogue_lettersSpelled X)))

/-- **The box of the closed tree of the hub is a step of the row at the matrix of the datum**
(`slHubTreeBoxed_of`, with the facts of the box of the hub, `slHubBoxAt_holds`). -/
theorem concrete_slHubTreeBoxed :
    SLHubTreeBoxed D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slHubTreeBoxed_of (kitLaws W (routeBlocks X)) (recordKit_detachedLocal X Cp.tagPeriod)
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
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

/-- **The record after the shaded doubled leaf keeps the runs of the diagram at the matrix of the datum**
(Lemma 14.9(b), Lemma 14.23), from the stages of the row (see the head of the file). -/
theorem concrete_slRuns :
    SLRunsPlus D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slRunsPlus_of_stages D (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar (concrete_slMove X Cp W)
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
    (recordKit_detachedLocal X Cp.tagPeriod)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (kitLaws W (routeBlocks X))
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters) (concrete_slPreBoxRow X Cp W)
    (slBoxMergeStage_of (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concrete_slBoxStage X Cp W)
      (slBoxedMergeFacts_holds (kitLaws W (routeBlocks X))
        (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
        (slBoxedTracksNonfinal_holds D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X)
          (routeBlocks X).letters (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W)
          dispScalar))) (concrete_slBoxStage X Cp W) (concrete_slBoxedFactsFinal X Cp W)
    (slHubRow_of (slHubBoxSteps_of (kitLaws W (routeBlocks X)) (recordKit_detachedLocal X Cp.tagPeriod)
      ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X Cp.tagPeriod)
      (recordKit_bank_letters X Cp.tagPeriod) (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) slHubKeys_of (concrete_slHubTreeBoxed X Cp W)))
    (concrete_slHubFactsFinal X Cp W)

/-- **The clauses of the construction of Lemma 14.23 at the matrix of the datum that the datum does not supply**,
from the stages of the row of the shaded doubled leaf (`concrete_slRuns`). -/
theorem section14ConcreteParts_of :
    Section14ConcreteParts X Cp W :=
  ⟨concrete_slRuns X Cp W⟩

end Route

end SymPlGH.Paper.Section14Record
