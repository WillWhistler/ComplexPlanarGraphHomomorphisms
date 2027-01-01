module

public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery
public import SymPlGH.Problem.PrimeIsingTypedSideTables
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# The cross-shore native language as a public GH query

The one primitive block is allowed between opposite shore tags.
There are no unary resources besides the intrinsic domains.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.HomogeneousSourceOrientation

/-- The original native language reaches the public symmetric block
through the fixed-field compiler for typed connected components. -/
noncomputable def crossDomainProductQuery {l r : ℕ} (P : Presentation l r) :
    DomainProductQuery P.field.planarHomBasis
      (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
      (Fin.elim0 : Fin 0 → Fin (l + r) → P.field.K) (fun _ => 1)
      (crossDomains l r) sidePolicies emptyPolicies
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value P.symmetricBlockPresentation) :=
  crossTypedPublicFieldFiniteQuery P

end SymPlGH.TwoSorted
