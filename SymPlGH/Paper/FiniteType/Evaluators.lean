module

public import SymPlGH.Assembly.Final

/-!
# The evaluation halves of the terminal theorems

The terminal theorems state, for every periodic lift of
finite raw type in either mode, that its problem is computable in
polynomial time (Theorem C). They are the fields `ordinaryEvaluation` and `sortedEvaluation`
of `Frontier`, filled by `frontierOfEvaluators` from the typed parity
evaluator of Theorem 17.1 and the even and odd cyclic evaluators at roots
of Theorems 14.1 and 15.1. These three evaluators are proved by the same
terms that prove the dichotomy, and are stated here on their own.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.GHStatement SymPlGH.Assembly

/-- The typed parity evaluator of Theorem 17.1: every ordinary lift with unit
scale and unit core diagonal, of order and class size at least two, with
finite raw type and a nonzero odd moment, is in FP. -/
theorem typedParityEvaluation : SymPlGH.Evaluation.Ordinary.TypedParityEvaluation :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.typedParityEvaluation_of_recordEvaluations
    (SymPlGH.Evaluation.Ordinary.TypedRecord.recordsFromCut
      (SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cutAssemblyQExists_of
        SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cutQDataExists_split)
      (SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cut_assembly_odd_exists
        SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cutKeySumsExists)
      OuterJoin.cutInputsEvery_fermion)

/-- The even cyclic evaluator at roots (Theorem 14.1). -/
theorem evenCyclicEvaluatorsAtRoots : SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots :=
  SymPlGH.Record.Direct.evenCyclicEvaluatorsAtRoots_of_labelledData
    (SymPlGH.Record.Direct.labelled_of_routeOpenInputs
      (SymPlGH.Record.Direct.routeOpenInputs_of_witnessEntry
        (OuterJoin.routeWitnessEvery_of_open OuterJoin.routeOpenEvery_entrances)
        (OuterJoin.routeEntryEvery_of_open OuterJoin.routeOpenEvery_entrances)))

open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.Final in
/-- The odd cyclic evaluator at roots (Theorem 15.1). -/
theorem oddCyclicEvaluatorsAtRoots : SymPlGH.Evaluation.Sorted.OddCyclicEvaluatorsAtRoots :=
  oddCyclicEvaluatorsAtRoots_of_compiledChoicePos (atCompiledChoicePos_of_openInputs
    ⟨(cellCodesPartsOf jCutDataEvery
      (cellsJBinderOf jCutDataEvery cellsJWholeDiag (cellsJBaseCrossLaws jCutDataEvery)
        (cells_j_legs_words_base jCutDataEvery)
        (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
        (cellsJLegsLam jCutDataEvery cellsJWholeDiag
          (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag))
        cellsJLegs_placeAction
        (fun C hs finite roots pair _ _ S cell L =>
          cell.jScaledPieceCountsAt_of_frames L
            (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots
            pair S cell) _ (cellsJFrameCounts C hs finite roots pair S cell L))
        (fun C hs finite roots pair _ _ S cell L =>
          cellsJReadersSelector C hs finite roots pair S cell L))).rnatCodesAtCells,
     rnatEntry_of_bentCellsMemClosed (fun h => rnatEntry_route_class h) rnatBentCellsMem,
     rnatCapTests_of_classFrames (rnatCapClassFramesAt_of_cellsMem rnatBentCellsMem)⟩)

/-- The frontier of the dichotomy at the three evaluators. Its finite raw
type is `EdgeProblem.FRT`. -/
noncomputable def frontier : Frontier :=
  frontierOfEvaluators typedParityEvaluation evenCyclicEvaluatorsAtRoots oddCyclicEvaluatorsAtRoots

/-- **Finite raw type of a periodic lift gives a polynomial-time algorithm**
(Theorem C, the evaluation direction): for an edge problem in ordinary or sorted mode that
is a periodic lift in its mode and has finite raw type, its public problem
is in FP. In sorted mode the public problem is the symmetric double of the
rectangular edge. -/
theorem fp_of_sheet_frt {S : EdgeProblem} (sheet : S.IsSheet) (finite : S.FRT) :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm S.member.2 :=
  frontier.fp_of_frt sheet finite

end SymPlGH.Paper.FiniteType
