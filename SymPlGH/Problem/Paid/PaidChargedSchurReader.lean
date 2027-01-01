module

public import SymPlGH.Problem.Paid.PaidCompensatedConjugateMark
public import SymPlGH.Problem.ChargedCrossFiniteQuery
public import SymPlGH.Problem.Paid.PaidOppositeDiamond
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The charged sandwich and its paid Schur reader

The forward and reverse bundles attach the two charged marks to
the retained row return. A transposed parallel copy cancels the
charges at the two exposed columns. The reverse diamond and its
parallel row return are paid in the same original mixed language.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.TypedIncidence SymPlGH.TypedPendant
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {K : Type} [Field K] [Algebra ℚ K] {q b u dt dimension : ℕ}

local notation "Colour" => Fin q

end SymPlGH.TwoSorted
