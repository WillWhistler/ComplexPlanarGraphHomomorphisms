module

public import SymPlGH.Decision.RealTest.Programs.Totality
public import SymPlGH.Decision.Replica

/-!
# The real solver

Section 45: a finite first-order formula on
real numbers with polynomial equalities and inequalities is decidable.

`decideTokens` decides the truth at the zero environment of the postfix code
of a first-order formula over the ordered field `ℝ` with integer coefficients
(`decideTokens_iff`, ill-formed codes are false).  It is computable by the
general theorem of the language (`decideTokens_computable`).  Rational
coefficients enter after clearing positive denominators; a real algebraic
parameter enters as a variable bound by `∃` together with its polynomial and
an isolating interval with rational endpoints.

`realSolver` packages the procedure as the `FormulaSolver` of
`SymPlGH.Decision.Replica` taken by the sheet verifiers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open SymPlGH.Algorithm.Language

/-- **The real solver is computable.** -/
theorem decideTokens_computable : Computable decideTokens :=
  (computable_closed Prog.decideTokensP Prog.decideTokensP_total).of_eq
    Prog.eval_decideTokensP

end SymPlGH.Decision.RealTest
