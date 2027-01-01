module

public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Statement.GHPresentationCoverage
public import SymPlGH.Statement.GHDecision
public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Assembly.RouteWitnessEveryRest
public import SymPlGH.Assembly.CellsJCutHBridgeEvery
public import SymPlGH.Assembly.CellsJCentreActLaws
public import SymPlGH.Assembly.CellsJHeadWeights
public import SymPlGH.Assembly.CellsJFrameCountsSelector
public import SymPlGH.Assembly.CellsJCentreSelector
public import SymPlGH.Assembly.CellsJReadersSelector
public import SymPlGH.Evaluation.Odd.Record.EntryRouteCells
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapClassInputs
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapFrameBentClass
public import SymPlGH.Evaluation.Odd.Record.EntryBentClosed
public import SymPlGH.Assembly.CellsJCentreRangeComm
public import SymPlGH.Assembly.CellsJRightMetJointWeights
public import SymPlGH.Assembly.CellsJRightWeightsIdem
public import SymPlGH.Assembly.CellsJRightInclusion
public import SymPlGH.Assembly.CellsJRightInclusionProducts
public import SymPlGH.Assembly.CellsJRightInclusionRows
public import SymPlGH.Assembly.CellsJCentrePassG
public import SymPlGH.Assembly.CellsJCentreMarginalPlain
public import SymPlGH.Assembly.CellsJCentreMarginalLeaf
public import SymPlGH.Assembly.CellsJCentrePlainZero
public import SymPlGH.Assembly.CellsJCentreSelectorCentral
public import SymPlGH.Assembly.CellsJCentreStar
public import SymPlGH.Assembly.CellsJHeadsImage
public import SymPlGH.Assembly.CellsJCentreActAdj
public import SymPlGH.Assembly.CellsJLegsActualAdj
public import SymPlGH.Assembly.CellsJLegsGramOneColumn
public import SymPlGH.Assembly.CellsJOneColumnEndMoment
public import SymPlGH.Assembly.CellsJEndMomentLeaf
public import SymPlGH.Assembly.CellsJLegsNatural
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellsMemClosed

/-! # The joint theorem

`statements` proves the dichotomy and the decidability statement together; `Solution.lean`
projects its two parts onto the certified theorems. This file does not import the challenge.

The dichotomy and the decidability statement are those of the data of the dichotomy (`OuterJoin.statements`,
Theorems A and 45.2): the inputs at the cut, the open data of the route at every entrance
(`routeOpenEvery_entrances`), the codes of every cell from the readers of the comparison codes with the bridge of the
comparison codes (`cellsJCutHBridgeEvery`), the frame counts of the head pieces through the selector of the centre
places (`cellsJFrameCounts_of_selector`) and the selector at the readers (`cellsJReadersSelector_of`), the complete
entries of every record frame at the members below the class corners (`rnatEntry_route_class`) and the cap tests at
the class frames (`rnatCapTests_of_classFrames`).
-/

@[expose] public section

namespace SymPlGH.Assembly.Final

open PlanarCounting.Statement SymPlGH

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record in
/-- The place actions of the scaled legs of the chart of the host letters on the sub-codes of the whole bundle at every
cell, from the bridge of the comparison codes (`cellsJScaledPlaceDiag`, `cellsJCutPlaceActions`). -/
theorem cellsJLegs_placeAction :
    type_of% (@cellsJScaledPlaceDiag jCutDataEvery cellsJWholeDiag (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
      (cellsJBaseCrossLaws jCutDataEvery)
      (by kernel_exact @cellsJCutPlaceActions (by kernel_exact @cellsJCutHBridgeEvery))
      (fun C hs finite roots pair _ _ S cell j => by
        kernel_exact ((RNatCell.cellSorts cell cell.gradeLetterDataOld
        cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
          (.comp j)).K.rangeIso_range))) :=
  @cellsJScaledPlaceDiag jCutDataEvery cellsJWholeDiag (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
      (cellsJBaseCrossLaws jCutDataEvery)
      (by kernel_exact @cellsJCutPlaceActions (by kernel_exact @cellsJCutHBridgeEvery))
      (fun C hs finite roots pair _ _ S cell j => by
        kernel_exact ((RNatCell.cellSorts cell cell.gradeLetterDataOld
        cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
          (.comp j)).K.rangeIso_range))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin in
/-- The host action of the centre acts by places at every cell (`cellsJCentreAct_placeAction_of_star`). -/
theorem cellsJCentre_placeAction :
    type_of% (@cellsJCentreAct_placeAction_of_star cellsJCentreAct
      (fun C hs finite roots pair _ _ S cell L => by kernel_refl)
      cellsJCentreStar) :=
  @cellsJCentreAct_placeAction_of_star cellsJCentreAct
      (fun C hs finite roots pair _ _ S cell L => by kernel_refl)
      cellsJCentreStar

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin in
/-- The Gram of the slices of the scaled legs at every cell is `d_B` times the projection off its kernel, from one
column of the head pin of the copied pair, from the moment of the traced end cut
(`cellsJLegs_gram_of_oneColumn`, `cellsJOneColumn_of_endMoment`). -/
theorem cellsJLegs_gram :
    type_of% (@cellsJLegs_gram_of_oneColumn cellsJLegs_actualAdj cellsJLegs_placeAction
      (cellsJOneColumn_of_endMoment cellsJLegs_actualAdj cellsJLegs_placeAction cellsJEndMomentData)) :=
  cellsJLegs_gram_of_oneColumn cellsJLegs_actualAdj cellsJLegs_placeAction
    (cellsJOneColumn_of_endMoment cellsJLegs_actualAdj cellsJLegs_placeAction cellsJEndMomentData)

open SymPlGH.Assembly.OuterJoin in
/-- The controlled first marginal of the host action of the centre at every cell, from its plain form
(`cellsJCentreMarginal_of_plain`). -/
theorem cells_j_centre_marginal : type_of% (@cellsJCentreMarginal_of_plain cellsJCentrePlain0) :=
  cellsJCentreMarginal_of_plain cellsJCentrePlain0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record in
/-- The frame counts of the head pieces at every cell through the selector of the centre
(`cellsJFrameCounts_of_selector`). -/
theorem cellsJFrameCounts :
    type_of% (@cellsJFrameCounts_of_selector cellsJCentreAct (fun C hs finite roots pair _ _ S cell L => by kernel_refl)
      cellsJCentreAct_natural cellsJCentre_placeAction cellsJCentreAct_actualAdj cellsJCentreMarginalF
      cells_j_centre_marginal cellsJCentreAct_algebraic
      cellsJHeadWeightL cellsJOldCopyL cellsJOldCopyR
      (cellsJHeadWeightL_idem_of cellsJLegs_placeAction cellsJLegs_gram
        (cellsJHeads_inImage_of cellsJLegs_placeAction))
      cellsJJointSlices_traces cellsJLegs_natural (cellsJCentreSelectorGOfMarginal cellsJCentreMarginalF)
      (cellsJCentreSelectorRead_ofMarginal (A := cellsJCentreAct) (F := cellsJCentreMarginalF) cells_j_centre_marginal
        cells_j_centre_selector_fam_central)
      (cellsJRightMet_of_jointWeights cellsJCentreAct cellsJCentreAct_natural cellsJCentre_placeAction
        (cellsJCentreRangeComm_of_marginal cellsJCentreAct cellsJCentreAct_natural cellsJCentre_placeAction
          cellsJCentreMarginalF cells_j_centre_marginal)
        cellsJOldCopyL cellsJOldCopyR cellsJLegs_natural
        (cellsJCentreSelectorGOfMarginal cellsJCentreMarginalF)
        (cellsJCentreSelectorRead_ofMarginal (A := cellsJCentreAct) (F := cellsJCentreMarginalF) cells_j_centre_marginal
          cells_j_centre_selector_fam_central)
        (by kernel_exact @cells_j_centre_pass_g)
        (cellsJRightWeights_idem
          (cellsJHeadWeightL_idem_of cellsJLegs_placeAction cellsJLegs_gram
            (cellsJHeads_inImage_of cellsJLegs_placeAction))
          (cellsJRightInclusion_zero cellsJRightInclusionRows cellsJRightInclusionProducts)
          (cellsJRightInclusion_one cellsJRightInclusionRows cellsJRightInclusionProducts)))) :=
  (cellsJFrameCounts_of_selector cellsJCentreAct (fun C hs finite roots pair _ _ S cell L => by kernel_refl)
    cellsJCentreAct_natural cellsJCentre_placeAction cellsJCentreAct_actualAdj cellsJCentreMarginalF
    cells_j_centre_marginal cellsJCentreAct_algebraic
    cellsJHeadWeightL cellsJOldCopyL cellsJOldCopyR
    (cellsJHeadWeightL_idem_of cellsJLegs_placeAction cellsJLegs_gram
      (cellsJHeads_inImage_of cellsJLegs_placeAction))
    cellsJJointSlices_traces cellsJLegs_natural (cellsJCentreSelectorGOfMarginal cellsJCentreMarginalF)
    (cellsJCentreSelectorRead_ofMarginal (A := cellsJCentreAct) (F := cellsJCentreMarginalF) cells_j_centre_marginal
      cells_j_centre_selector_fam_central)
    (cellsJRightMet_of_jointWeights cellsJCentreAct cellsJCentreAct_natural cellsJCentre_placeAction
      (cellsJCentreRangeComm_of_marginal cellsJCentreAct cellsJCentreAct_natural cellsJCentre_placeAction
        cellsJCentreMarginalF cells_j_centre_marginal)
      cellsJOldCopyL cellsJOldCopyR cellsJLegs_natural
      (cellsJCentreSelectorGOfMarginal cellsJCentreMarginalF)
      (cellsJCentreSelectorRead_ofMarginal (A := cellsJCentreAct) (F := cellsJCentreMarginalF) cells_j_centre_marginal
        cells_j_centre_selector_fam_central)
      (by kernel_exact @cells_j_centre_pass_g)
      (cellsJRightWeights_idem
        (cellsJHeadWeightL_idem_of cellsJLegs_placeAction cellsJLegs_gram
          (cellsJHeads_inImage_of cellsJLegs_placeAction))
        (cellsJRightInclusion_zero cellsJRightInclusionRows cellsJRightInclusionProducts)
        (cellsJRightInclusion_one cellsJRightInclusionRows cellsJRightInclusionProducts))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record in
/-- The selector of the centre at the readers of the Solution (`cellsJReadersSelector_of`). -/
theorem cellsJReadersSelector :
    type_of% (@cellsJReadersSelector_of (cellsJCentreSelectorGOfMarginal cellsJCentreMarginalF)
      (cellsJCentreSelectorRead_ofMarginal (A := cellsJCentreAct) (F := cellsJCentreMarginalF) cells_j_centre_marginal
        cells_j_centre_selector_fam_central)
      (cellsJCentreRangeComm_of_marginal cellsJCentreAct cellsJCentreAct_natural cellsJCentre_placeAction
        cellsJCentreMarginalF cells_j_centre_marginal)
      (fun C hs finite roots pair _ _ S cell L _ _ R' X J hmem hright _ => by
        kernel_exact cells_j_centre_pass_g0 C hs finite roots pair S cell L R' X J hmem hright)) :=
  (cellsJReadersSelector_of (cellsJCentreSelectorGOfMarginal cellsJCentreMarginalF)
    (cellsJCentreSelectorRead_ofMarginal (A := cellsJCentreAct) (F := cellsJCentreMarginalF) cells_j_centre_marginal
      cells_j_centre_selector_fam_central)
    (cellsJCentreRangeComm_of_marginal cellsJCentreAct cellsJCentreAct_natural cellsJCentre_placeAction
      cellsJCentreMarginalF cells_j_centre_marginal)
    (fun C hs finite roots pair _ _ S cell L _ _ R' X J hmem hright _ => by
      kernel_exact cells_j_centre_pass_g0 C hs finite roots pair S cell L R' X J hmem hright))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord in
/-- The dichotomy and the decidability statement together (`OuterJoin.statements`): the codes of every cell from the
readers of the comparison codes, and the complete entries and the cap tests at the class frames from one proof of the
bent cells at the members (`rnatEntry_of_bentCellsMemClosed`, `rnatCapClassFramesAt_of_cellsMem`). -/
theorem statements :
    SymPlGH.GHStatement.DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement :=
  SymPlGH.Assembly.OuterJoin.statements cutInputsEvery_fermion
    (Ribbon.cutAssemblyQExists_of Ribbon.cutQDataExists_split) Ribbon.cutKeySumsExists
    (routeWitnessEvery_of_open routeOpenEvery_entrances) (routeEntryEvery_of_open routeOpenEvery_entrances)
    (cellCodesPartsOf jCutDataEvery
      (cellsJBinderOf jCutDataEvery cellsJWholeDiag (cellsJBaseCrossLaws jCutDataEvery)
        (cells_j_legs_words_base jCutDataEvery)
        (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
        (cellsJLegsLam jCutDataEvery cellsJWholeDiag (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag))
        cellsJLegs_placeAction
        (fun C hs finite roots pair _ _ S cell L =>
          cell.jScaledPieceCountsAt_of_frames L (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots
            pair S cell) _ (cellsJFrameCounts C hs finite roots pair S cell L))
        (fun C hs finite roots pair _ _ S cell L =>
          cellsJReadersSelector C hs finite roots pair S cell L))).rnatCodesAtCells
    (rnatEntry_of_bentCellsMemClosed (fun h => rnatEntry_route_class h) rnatBentCellsMem)
    (rnatCapTests_of_classFrames (rnatCapClassFramesAt_of_cellsMem rnatBentCellsMem))

end SymPlGH.Assembly.Final
