module

public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkWordProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Official one-query restriction by a left mark word

When the product of a fixed word of actual left unary entries is a
support indicator, inserting that word at every left vertex gives a
source-paid one-query reduction to the original presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical
open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

private abbrev FieldBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
