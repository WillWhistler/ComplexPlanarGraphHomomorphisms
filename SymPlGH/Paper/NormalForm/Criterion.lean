module

public import SymPlGH.Paper.NormalForm.Defs
public import SymPlGH.Paper.Statement.Defs

/-!
# The criterion of Theorem A as a statement

Theorem A by its criterion: the problem of a presentation is in FP when every
block of the support of its matrix, over the algebraic numbers, is an isolated
colour or has a normal form whose Hadamard part has finite type, and it is
`#P`-hard otherwise (`CriterionStatement`, with the criterion `CriterionHolds`).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-- **Theorem A, by its criterion.** For every presentation: if every block of
the support of its matrix is an isolated colour or has a normal form whose
Hadamard part has finite type, its problem is in FP; otherwise its problem is
`#P`-hard. -/
def CriterionStatement : Prop :=
  ∀ (q : ℕ) (P : Presentation q),
    (CriterionHolds P → HasPolynomialTimeAlgorithm P) ∧ (¬ CriterionHolds P → IsTuringHard P)

end SymPlGH.Paper
