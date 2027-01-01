module

public import SymPlGH.Bridge.Map.MapPrimalChargeWord
public import SymPlGH.Bridge.Map.MapPrimalVertexChildOrder
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWord
public import SymPlGH.Core.Finite.FiniteGroupRootedGauge
/-!
# Root-free physical charge words

The symbolic parent-edge, residual, prefix, and root words use only
nonroot charge coordinates. Their values are therefore unchanged when
the unused root coordinate of a charge function changes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Core
open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- Replace the unconstrained root charge by the identity. -/
noncomputable def MapTreeCotreeCertificate.normalizedPrimalCharges
    {G : Type} [Group G]
    (charge : NumericMapVertex code → G) :
    certificate.primal.RootFixed (G := G) :=
  ⟨fun vertex => if vertex = certificate.primal.root then 1
    else charge vertex, by simp⟩

/-- At every vertex other than the primal root, the normalized charge equals the original charge. -/
@[simp] theorem MapTreeCotreeCertificate.normalizedPrimalCharges_nonroot
    {G : Type} [Group G]
    (charge : NumericMapVertex code → G)
    (vertex : NumericMapVertex code)
    (hvertex : vertex ≠ certificate.primal.root) :
    (certificate.normalizedPrimalCharges charge).1 vertex =
      charge vertex := by
  simp [MapTreeCotreeCertificate.normalizedPrimalCharges,
    hvertex]

end SymPlGH.Bridge
