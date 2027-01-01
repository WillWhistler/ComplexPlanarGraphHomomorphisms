module

public import SymPlGH.Assembly.Conditional
public import SymPlGH.Structure.Closed
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed
public import SymPlGH.Hardness.Sorted.SortedNecessityClosed
public import SymPlGH.Evaluation.Parity.Export
public import SymPlGH.Evaluation.Parity.SortedFRT
public import SymPlGH.Evaluation.SortedPhase

/-!
# The dichotomy from the three evaluators

Theorem A with the chapters named in the fields of `Frontier`.
Finite raw type is `EdgeProblem.FRT`. Structure on both kinds of sheet is
`ordinaryStructure` and `sortedStructure` (M1–M8), necessity is
`ordinaryNecessity` (T1, O1–O3) and `sortedNecessity` (T1, B1–B5). Sorted
evaluation is `sortedEvaluation_atRoots` (E1–E6) from the even and odd
cyclic evaluators at roots Theorems 14.1 and 15.1. Ordinary evaluation is
`ordinaryEvaluation_of_parity` (Lemma 45.1) from the typed parity
evaluator (Lemma 17.26), the sorted evaluation and the two reductions of
Lemma 45.1 and Theorem 16.8 (`allEvenSortedTransfer`). The dichotomy follows (`Frontier.dichotomy`).
-/

@[expose] public section

namespace SymPlGH.Assembly

open SymPlGH.GHStatement

/-- **The frontier** from the typed parity evaluator and the even and odd
cyclic evaluators at roots. -/
noncomputable def frontierOfEvaluators (typed : SymPlGH.Evaluation.Ordinary.TypedParityEvaluation)
    (even : SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots)
    (odd : SymPlGH.Evaluation.Sorted.OddCyclicEvaluatorsAtRoots) : Frontier where
  FRT := EdgeProblem.FRT
  ordinaryStructure := ordinaryStructure
  sortedStructure := sortedStructure
  ordinaryNecessity := SymPlGH.Hardness.Ordinary.ordinaryNecessity
  sortedNecessity := SymPlGH.Hardness.Sorted.sortedNecessity
  ordinaryEvaluation := SymPlGH.Evaluation.Parity.ordinaryEvaluation_of_parity typed
    (SymPlGH.Evaluation.Sorted.sortedEvaluation_atRoots even odd)
    SymPlGH.Evaluation.Parity.allEvenSortedTransfer
  sortedEvaluation := SymPlGH.Evaluation.Sorted.sortedEvaluation_atRoots even odd

end SymPlGH.Assembly
