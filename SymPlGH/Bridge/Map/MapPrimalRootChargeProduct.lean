module

public import SymPlGH.Bridge.Map.MapPrimalVertexChildOrder
public import Mathlib
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeTriangular
/-!
# Root charge in the physical cyclic vertex order

The root has no parent slot. Its entire rotation row consists of
outgoing child-tree edges and edges outside the primal tree. Thus its
residual product is the ordered inverse-child product, determined by
the nonroot edge variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The darts of the root vertex in cyclic order. -/
noncomputable def MapTreeCotreeCertificate.primalRootRow :
    List (Fin code.dartCount) :=
  orbitPortList (code.rotationPermutation hwell)
    certificate.primal.root.val

/-- The children of the root along its row. -/
noncomputable def MapTreeCotreeCertificate.primalRootChildren :
    List (NumericMapVertex code) :=
  certificate.primalRootRow.filterMap
    (certificate.primalChildAt certificate.primal.root)

end SymPlGH.Bridge
