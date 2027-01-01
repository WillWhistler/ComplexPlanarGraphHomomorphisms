module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePaidScalars

/-!
# Paid source-wide contraction of case-one physical components

Every selected path or cycle packet is evaluated by an exact-field
transfer fold. The component values and the nullary vertex factors
are then multiplied by a source-paid field product. Identifying this
contraction with the original mixed Holant sum is a separate finite
factorization theorem.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

private abbrev P (E : ExactFieldPresentation) :=
  binaryMixedHolantValueCodec E

end SymPlGH.GHStatement
