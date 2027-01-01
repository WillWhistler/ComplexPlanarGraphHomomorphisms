module

public import SymPlGH.Assembly.OuterJoin
public import SymPlGH.Evaluation.Ordinary.Record.Assembly
public import SymPlGH.Even.Direct.LabelledRouteData
public import SymPlGH.Evaluation.Odd.Record.CompiledSupport
public import SymPlGH.Decision.Even.Open.EvenMovesAt
public import SymPlGH.Decision.Even.Exist.EvenCertAtFRT

/-!
# The dichotomy and the decidability statement at the inputs of the reductions

Theorems A and 45.2. The statements follow from the three evaluators and the
four branches of the decision (`statements_of_branches`). The two inputs of the sorted even branch hold:

* the open moves of Theorem 42.1 at every passing certificate (`evenMovesAt_moreQ`);
* coverage of the sorted even branch by the certificates of bounded code (`sortedEvenCovered`).

The other inputs follow from their reductions:

* the typed parity evaluator of Lemma 17.26 from a record evaluation at every presentation of the normal form
  of Section 17 (`typedParityEvaluation_of_recordEvaluations`);
* the even cyclic evaluator at roots of Theorem 14.1 from the data of the record route of the labelled frame
  (Section 14) at every even datum with finite raw type and a conjugation with roots
  (`LabelledRouteData`, `evenCyclicEvaluatorsAtRoots_of_labelledData`);
* the odd cyclic evaluator at roots of Theorem 15.1: at entry period one from the single colour, at entry period
  `m ≥ 2` through the presentation read at entry period `2m` (Section 41), from one compilation with its support
  data at every support pair there (`AtCompiledChoicePos`, `oddCyclicEvaluatorsAtRoots_of_compiledChoicePos`);
* coverage of the ordinary branch from completeness of its rows at a computable size
  (`ordinaryOddCovered_of_completeB`);
* a specification of the sorted odd branch from one that is sound given Lemma 45.1 and complete with its
  bound (`sortedOddSpecified_of_completeB`).

So the statements hold at these inputs (`statements_of_frontier`).
-/

@[expose] public section

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement
open SymPlGH.Decision.Bounded SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch

/-- **The dichotomy and the decidability statement at the inputs of the reductions**
(Theorems A and 45.2): from a record evaluation at every presentation of the normal form, the data
of the labelled record
route at every even datum, one compilation of the odd record inputs with its support data at entry period at least
four, completeness of the ordinary rows at a computable size, and a specification of the sorted odd branch sound given
Lemma 45.1 and complete with its bound. The sorted even branch enters through the open moves at the even certificates
(`evenMovesAt_moreQ`) and its coverage (`sortedEvenCovered`). -/
theorem statements_of_frontier
    (records : ∀ {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
      (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)),
      L.scale = 1 → (∀ a, L.core a a = 1) → 2 ≤ L.rowSize → 2 ≤ L.order →
      SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P) →
      (∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment L a n ≠ 0) →
      Nonempty (SymPlGH.Evaluation.Ordinary.TypedRecord.TypedRecordEvaluation P))
    (labelled : ∀ {q : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R : SymPlGH.TwoSorted.ResiduePalette P}
      {frame : SymPlGH.TwoSorted.FramedProductData P R} {period : ℕ}
      (C : SymPlGH.TwoSorted.FramedCyclicPresentation frame period),
      SymPlGH.TwoSorted.FramedCyclicPresentation.IsEvenDatum frame period → C.HasFiniteRawType →
        frame.ConjugationRoots → 0 < q ∧ Nonempty (SymPlGH.Record.Direct.LabelledRouteData frame C))
    (choice : SymPlGH.Evaluation.Odd.Record.AtCompiledChoicePos)
    {n : SheetCode → ℕ} {hn : Computable n}
    (hord : BranchCompleteB (fun _ => ofBranchSpec ordinaryRows n hn) .ordinaryOdd)
    {so : BoundedSpec} (hsoS : BranchSoundBP (fun _ => so) .sortedOdd)
    (hsoC : BranchCompleteB (fun _ => so) .sortedOdd) :
    DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement :=
  statements_of_branches
    (SymPlGH.Evaluation.Ordinary.TypedRecord.typedParityEvaluation_of_recordEvaluations records)
    (SymPlGH.Record.Direct.evenCyclicEvaluatorsAtRoots_of_labelledData labelled)
    (SymPlGH.Evaluation.Odd.Record.oddCyclicEvaluatorsAtRoots_of_compiledChoicePos choice)
    (ordinaryOddCovered_of_completeB hord) (sortedOddSpecified_of_completeB hsoS hsoC)
    SymPlGH.Decision.Even.Open.evenMovesAt_moreQ SymPlGH.Decision.Even.Exist.sortedEvenCovered

end SymPlGH.Assembly.OuterJoin
