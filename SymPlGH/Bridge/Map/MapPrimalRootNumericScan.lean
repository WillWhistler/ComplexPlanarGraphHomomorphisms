module

public import SymPlGH.Bridge.Map.MapPrimalVertexNumericTour
public import SymPlGH.Bridge.Map.MapPrimalVertexChildOrder
public import SymPlGH.Bridge.Map.MapPrimalRootChargeProduct

/-!
# Numeric scan of the primal root row

The root has no parent slot, so its complete numeric rotation tour
is scanned for selected child edges. This yields the exact cyclic
word used to compute the root charge from nonroot coordinates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The numeric darts of the root vertex in cyclic order. -/
def MapTreeCotreeCertificate.primalNumericRootRow : List ℕ :=
  numericOrbitTour (numericSuccessorTable code.rotation)
    certificate.primal.root.val.val

/-- The numeric root row is the root row of dart indices. -/
theorem MapTreeCotreeCertificate.primalNumericRootRow_eq :
    certificate.primalNumericRootRow =
      certificate.primalRootRow.map Fin.val := by
  exact numericOrbitTour_rotation_orbitPortList code hwell
    certificate.primal.root.val

end SymPlGH.Bridge
