module

public import SymPlGH.Problem.Ordered.OrderedPathFiniteQuery
public import SymPlGH.Problem.Paid.PaidBinarySupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# Contract an actual selector into its row equivalence

A selector reads an optional label on its row port and a surjective
label on its column port. Contracting two copies and applying support
interpolation gives the exact equivalence on the occupied row fibres.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.TypedPendant
open SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {K J : Type} [Field K] [Algebra ℚ K] {q b u dt dimension : ℕ}
  {Q W : Type} {queryBits : SymPlGH.BitEncoding Q} {answerBits : SymPlGH.BitEncoding W}
  {oracle : Q → W}

local notation "Colour" => Fin q

end SymPlGH.TwoSorted
