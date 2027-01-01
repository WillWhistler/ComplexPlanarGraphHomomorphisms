module

public import SymPlGH.Problem.Ordered.OrderedPathFiniteQuery
public import SymPlGH.Problem.TypedSourceMark
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Marked cross bundles and their series prefixes

A fixed parallel bundle carries a unary at its source. A placed
same-shore edge then prefixes the bundle. Intermediate labels are
removed from the source language by fixed binary relabelling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {K : Type} [Field K] [Algebra ℚ K]
  {q b u dt dimension : ℕ}
  {Q W : Type} {queryBits : SymPlGH.BitEncoding Q} {answerBits : SymPlGH.BitEncoding W}
  {oracle : Q → W}

local notation "Colour" => Fin q

end SymPlGH.TwoSorted
