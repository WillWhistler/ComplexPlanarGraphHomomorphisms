module

public import SymPlGH.Assembly.SolutionOpen
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestCorner
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceSupportsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCentreCores
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutCodesAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutOwn

/-!
# The codes of every cell and the data of the host of the cell from their parts at the real solution

Section 15.

The parts of the codes of every cell (`CellCodesParts`) come from the comparison codes on the cut range
`J = (D ⊗ D) J′` at a choice of their laws at every cell (`jCutCompEvery`): their self-passage from the crossing of the
lift word fixing the carried product (`jCutCompEvery_selfPassMul`), their bridges and the slot-conjugate classes of
their passages, the two-pair symmetry of the codes at the sorts from the double crossings of the grade code and of the
code of the centre (`cells_twoPairSymm₂_cut`), the ranked readers acting through the legs of the pair at the old codes
of these comparison codes on pin-summed sub-codes, and the comparison codes at the sorts pin-summed sub-codes of the
comparison code of the cell (`cellsJCutCodesAtD_cut`,
`cellCodesPartsOf`). The facts of the frame parts
(`RNatBentFrameRest`) come from the copy cut data of the copies of the centre, the positions of the points at the
pieces from their position laws (read by the selectors at the places of the centre) and their supports
(`rnatBentPieceSupports`, `rnatBentPiecePositions_of_parts`), and the laws of the turned pair actions at every corner
(`RNatBentTurnedLaws`); the inputs of the projection rule (`RNatBentRuleInputs`) from
(C2) at the single-lift cables and the rule of their copies. With the double crossing of the uncut host these give the
codes and bent fields of the data of the routes (`SolutionOpen.ofParts`) and hence the two statements
(`statements_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes

/-- **The parts of the codes of every cell from the comparison codes on the cut range** (Section 15):
at a choice of the laws of the comparison code on the cut range at every cell, which includes the
crossing of the lift word fixing the carried product, and sub-code data of the comparison codes with ranked readers
acting through the legs of the pair at the codes on those sub-codes; the two-pair symmetry of the codes at the sorts
from the double crossings of the grade code and of the code of the centre (`cells_gradeCentre_cores`). -/
def cellCodesPartsOf (hJ : CellsJCutCompData)
    (J : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Σ' (kc : Fin 2 → ℕ)
            (Dd : ∀ j, RNatCell.CellDiagData cell (jCutCompEvery hJ C hs finite roots pair S cell j).K
              (jCutCompEvery hJ C hs finite roots pair S cell j).Pw (kc j))
            (_ : cell.DiagNatQ (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
              (jCutCompEvery hJ C hs finite roots pair S cell)) kc Dd),
            ∀ L : CrossLaws (cell.oldCodesD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd),
              RNatCell.CellReadersActP cell
                (cell.oldCodesD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd) L) :
    CellCodesParts where
  comp := jCutCompEvery hJ
  hself := jCutCompEvery_selfPassMul hJ
  bridge := jCutCompEveryBridge hJ
  hJ := fun C hs finite roots pair _ _ S cell => (hJ C hs finite roots pair S cell).cutComp
  conj_lift := jCutCompEvery_conjLiftNatural hJ
  hsym := cells_twoPairSymm₂_cut hJ cells_gradeCentre_cores
  J := fun C hs finite roots pair _ _ S cell => ⟨J C hs finite roots pair S cell⟩
  hJc := cellsJCutCodesAtD_cut hJ

/-- **The facts of the frame parts from the copy cuts, the position laws of the pieces and the laws of the turned
pair actions** (Section 15), the supports of the pieces given (`rnatBentPieceSupports`). -/
theorem rnatBentFrameRest_of_producers (hcut : RNatBentCopyCuts) (hpl : RNatBentPiecePosLaws)
    (hturn : RNatBentTurnedLaws) : RNatBentFrameRest :=
  @rnatBentFrameRest_of_parts @hcut (@rnatBentPiecePositions_of_parts @rnatBentPieceSupports @hpl) @hturn

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct
open SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record (CellCodesParts RNatHostLiftCore RNatBentC2 RNatBentPinRule RNatBentCopyCuts
  RNatBentPiecePosLaws RNatBentTurnedLaws CellsJCutCompData
  jCutCompEvery cellCodesPartsOf
  rnatBentRuleInputs_of_parts rnatBentFrameRest_of_producers)

/-- **The data of the routes from the parts of the codes and of the data of the host of the cell** (Section 15). -/
def SolutionOpen.ofParts (cut : CutInputsEveryP) (cutQ : Ribbon.CutQDataExists) (route : RouteOpenEvery)
    (hJ : CellsJCutCompData)
    (J : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Σ' (kc : Fin 2 → ℕ)
            (Dd : ∀ j, RNatCell.CellDiagData cell (jCutCompEvery hJ C hs finite roots pair S cell j).K
              (jCutCompEvery hJ C hs finite roots pair S cell j).Pw (kc j))
            (_ : cell.DiagNatQ (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
              (jCutCompEvery hJ C hs finite roots pair S cell)) kc Dd),
            ∀ L : CrossLaws (cell.oldCodesD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd),
              RNatCell.CellReadersActP cell
                (cell.oldCodesD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd) L)
    (hcore : RNatHostLiftCore) (hC2 : RNatBentC2) (hpin : RNatBentPinRule) (hcut : RNatBentCopyCuts)
    (hpl : RNatBentPiecePosLaws) (hturn : RNatBentTurnedLaws) : SolutionOpen where
  cut := cut
  cutQ := cutQ
  route := @route
  codes := cellCodesPartsOf hJ J
  hostCore := @hcore
  rule := @rnatBentRuleInputs_of_parts @hC2 @hpin
  bent := @rnatBentFrameRest_of_producers @hcut @hpl @hturn

end SymPlGH.Assembly.OuterJoin
