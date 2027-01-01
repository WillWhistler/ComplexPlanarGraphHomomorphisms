module

public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Official one-query left support restriction

When an actual unary palette entry is the indicator of a specified
left support, its insertion gives a source-paid one-query reduction
from the restricted presentation to the original presentation.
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
