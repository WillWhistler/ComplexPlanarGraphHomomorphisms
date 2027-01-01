module

public import SymPlGH.Problem.TwoSorted.TwoSortedVirtualLeftFieldProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Official one-query substitution of a virtual left unary field

The virtual unary is exactly the product of a fixed word of actual
left fields. The compiler replaces each occurrence with that word in
the public input and preserves the exact value. The number of marks
in the word is fixed with the palette, so the writer is polynomial time.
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
