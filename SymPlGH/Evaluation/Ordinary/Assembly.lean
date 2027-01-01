module

public import SymPlGH.Evaluation.Summation.Direct
public import SymPlGH.Assembly.FiniteType

/-!
# Ordinary evaluation from its two branches

See Theorem 17.1. After the normalization of Lemma 6.7 the odd moments are
tested over one period. If all vanish, Section 16 reduces it to the sorted problem
(Corollary 16.9). Otherwise the typed parity construction of Section 17 and the five
statements Theorem 17.23 and Lemmas 17.24, 17.26, 17.27 and 17.28 are exactly the five hypotheses of
Theorem 12.10 for the public value, and the common evaluation
theorem gives a polynomial-time algorithm.

`ordinaryEvaluation_of_branches` assembles the field
`Frontier.ordinaryEvaluation` (at `FRT := EdgeProblem.FRT`) from the two
branches, for any branch predicate. `TypedParityRecords` is the statement
of Theorem 17.23 and Lemmas 17.24, 17.26, 17.27 and 17.28 (Theorem 17.1) in the form consumed here.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Assembly SymPlGH.Evaluation.Summation PlanarCounting.Statement SymPlGH.GHStatement

end SymPlGH.Evaluation.Ordinary
