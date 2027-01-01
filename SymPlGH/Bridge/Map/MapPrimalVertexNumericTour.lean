module

public import SymPlGH.Bridge.Map.MapPrimalVertexParentLastRow
public import SymPlGH.Source.Map.MapNumericOrbitPortTour

/-!
# Source-paid numeric rows of a rooted primal tree

The selected parent dart fixes the cyclic starting point of each
physical vertex row. The finite numeric orbit-tour machine
prints precisely that parent-last row, including singleton vertices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The numeric rotation row starts immediately after the dart
opposite the selected parent-tree dart. -/
def MapTreeCotreeCertificate.primalNumericVertexRow
    (vertex : NumericMapVertex code) : List ℕ :=
  numericOrbitTour (numericSuccessorTable code.rotation)
    (code.rotation (certificate.primalParentDart vertex)).val

/-- The numeric row of a primal vertex lists the numbers of its parent-last row. -/
theorem MapTreeCotreeCertificate.primalNumericVertexRow_eq
    (vertex : NumericMapVertex code) :
    certificate.primalNumericVertexRow vertex =
      (certificate.primalVertexRow vertex).map Fin.val := by
  unfold MapTreeCotreeCertificate.primalNumericVertexRow
  change numericOrbitTour
      (numericSuccessorTable code.rotation)
      (code.rotation (certificate.primalParentDart vertex)).val =
    (MapCode.orbitPortList (code.rotationPermutation hwell)
      (code.rotation (certificate.primalParentDart vertex))).map
        Fin.val
  exact numericOrbitTour_rotation_orbitPortList code hwell _

end SymPlGH.Bridge
