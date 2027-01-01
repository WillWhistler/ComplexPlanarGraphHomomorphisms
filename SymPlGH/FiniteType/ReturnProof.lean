module

public import SymPlGH.FiniteType.ReturnSorted

/-!
# The actual neutral return: proof

Theorem 26.7 for every sheet, from the test at one terminal (Theorem 26.1).
`ReturnTheorem` (stated in `SymPlGH.FiniteType.Return`) follows from the
one imported hypothesis `UnaryTestOfNonhard`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

open SymPlGH.FiniteType

/-- **(Theorem 26.7) for a sheet**: the unary test and failure of FRT give an
actual neutral return on the chosen shore. -/
theorem EdgeProblem.neutralReturn_of_unaryTest (S : EdgeProblem) (h : S.IsSheet)
    (unary : S.UnaryTest) (notFRT : ¬ S.FRT) : S.NeutralReturn h := by
  cases S with
  | ordinary P =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
    exact ordinary_actualReturn (Classical.choice h) unary notFRT
  | sorted F B =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
    exact sorted_actualReturn (Classical.choice h) unary notFRT

/-- **The common obstruction** (Corollary 26.8), from the unary test of
Corollary 26.8 under nonhardness. -/
theorem returnTheorem (unaryTest : UnaryTestOfNonhard) : ReturnTheorem :=
  fun S h notHard notFRT => S.neutralReturn_of_unaryTest h (unaryTest S h notHard) notFRT

end SymPlGH.Assembly
