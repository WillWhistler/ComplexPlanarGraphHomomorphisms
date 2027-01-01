module

public import SymPlGH.Algorithm.Pfaffian.GaussianSelectionOccupation

/-!
# Weight factorization of a combined Gaussian matching

The intrinsic matching sign is handled separately. The unsigned
weight of a selected local-or-wire edge set splits exactly into its
local coefficient product and wire cup product. The latter is indexed
by canonical Fock mode pairs when the wire family consists of paired
canonical cups.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The weight of a selection of combined edges factors into the local weights and the wire
    weights. -/
theorem selectedCombinedWeight_prod
    {K : Type} [CommMonoid K]
    {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + wireCount))) :
    (∏ row ∈ selected,
      (combinedGaussianEdges localEdges wireEdges row).weight) =
      (∏ row : Fin localCount,
        if Fin.castAdd wireCount row ∈ selected then
          (localEdges row).weight else 1) *
      (∏ row : Fin wireCount,
        if Fin.natAdd localCount row ∈ selected then
          (wireEdges row).weight else 1) := by
  calc
    (∏ row ∈ selected,
      (combinedGaussianEdges localEdges wireEdges row).weight) =
        ∏ row : Fin (localCount + wireCount),
          if row ∈ selected then
            (combinedGaussianEdges localEdges wireEdges row).weight
          else 1 := by
        rw [← Finset.prod_filter]
        congr 1
        ext row
        simp
    _ = _ := by
      rw [Fin.prod_univ_add]
      simp [combinedGaussianEdges]

/-- On canonical wire cups, the wire factor is the product of the
selected cup weights, one per Fock mode pair. -/
theorem selectedCanonicalWireWeight_prod
    {K : Type} [CommMonoid K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m))) :
    (∏ row ∈ selected,
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight) row).weight) =
      (∏ row : Fin localCount,
        if Fin.castAdd m row ∈ selected then
          (localEdges row).weight else 1) *
      (∏ pair : Fin m,
        if Fin.natAdd localCount pair ∈ selected then
          weight pair else 1) := by
  simpa [canonicalWireEdgeFamily] using
    selectedCombinedWeight_prod localEdges
      (canonicalWireEdgeFamily m weight) selected

end SymPlGH.Algorithm.Pfaffian.Gaussian
