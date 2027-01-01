module

public import SymPlGH.Assembly.CellsJCentreActLaws
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarRead
public import SymPlGH.Assembly.Notation

/-!
# The `*`-law of the action of the centre at every cell (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

At every cell the turned action of the centre at the scale `κ = a / s` has the `*`-law `A_wᴴ = Σ_v S(v, w) A_v`
with the star `S = centreStarZ` of the coordinates of the opened host word (`centreTurnAct_star`, from the `*`-law
of the chart of the twisted vacuum read at the pins), and `S`, at the coordinates of the code of the centre
(`centreStarZD`), restricts to the cup of the code (`centreStar_cup`): the premise of
`cellsJCentreAct_placeAction_of_star` (`cellsJCentreStar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open ResolvedChargedData
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD

/-- **The leaf of the `*`-law of the action of the centre** (Lemma 15.17): at every cell the turned action
of the centre has the `*`-law with the star `centreStarZ` of the coordinates, which restricts to the cup of the code
of the centre (the `hstar` premise of `cellsJCentreAct_placeAction_of_star`). -/
theorem cellsJCentreStar :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ Sz : Matrix (openedIdx S (DtD RNatSort.centre).word) (openedIdx S (DtD RNatSort.centre).word) ℂ,
          (∀ w, (RNatCell.centreTurnAct cell (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf w)ᴴ =
            ∑ v, Sz v w • RNatCell.centreTurnAct cell (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf v) ∧
          ∀ c h, (((DtD RNatSort.centre).emb)ᴴ * Sz * (DtD RNatSort.centre).emb.map (starRingEnd ℂ)) c h =
            ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).cup h c := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L
  exact kex% (RNatCell.centreStarZD cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1) (RNatCell.centreTurnAct_star cell)
    (RNatCell.centreStar_cup cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 L)

end SymPlGH.Assembly.OuterJoin
