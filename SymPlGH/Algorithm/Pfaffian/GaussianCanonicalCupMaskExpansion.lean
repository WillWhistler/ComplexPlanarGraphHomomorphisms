module

public import SymPlGH.Algorithm.Pfaffian.GaussianSelectionWeightFactor

/-!
# Canonical wire-mask expansion of a local Gaussian Pfaffian

The perfect labelled edge-set expansion can be grouped by its
selected canonical cup edges. Each wire mask contributes its cup
weight product times a signed local-matching coefficient. This is an
exact finite identity; identifying that coefficient with the Fock
state coefficient and its Koszul sign remains a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The selected canonical wire pairs among a combined labelled edge
set. -/
def selectedCanonicalWirePairs
    {m localCount : ℕ}
    (selected : Finset (Fin (localCount + m))) :
    Finset (Fin m) :=
  Finset.univ.filter fun pair =>
    Fin.natAdd localCount pair ∈ selected

/-- A wire pair is selected exactly when its index after the local rows is selected. -/
theorem selectedCanonicalWirePairs_mem_iff
    {m localCount : ℕ}
    (selected : Finset (Fin (localCount + m)))
    (pair : Fin m) :
    pair ∈ selectedCanonicalWirePairs selected ↔
      Fin.natAdd localCount pair ∈ selected := by
  simp [selectedCanonicalWirePairs]

/-- The product of the weights of the selected canonical wires is the mask product over the
    selected pairs. -/
theorem selectedCanonicalWireWeight_eq_maskProduct
    {K : Type} [CommMonoid K]
    {m localCount : ℕ}
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m))) :
    (∏ pair : Fin m,
      if Fin.natAdd localCount pair ∈ selected then
        weight pair else 1) =
      ∏ pair ∈ selectedCanonicalWirePairs selected,
        weight pair := by
  rw [← Finset.prod_filter]
  rfl

/-- The canonical wire matrix is the skew adjacency of the labelled
canonical cup family. -/
theorem skewAdjacency_canonicalWireEdgeFamily
    {K : Type} [Field K]
    (m : ℕ) (weight : Fin m → K) :
    skewAdjacency (canonicalWireEdgeFamily m weight) =
      canonicalWireMatrix m weight := by
  rw [← sparseQuadraticMatrix_physicalGaussianEdges
    (canonicalWireEdgeFamily m weight),
    physicalGaussianEdges_canonicalWireEdgeFamily,
    sparseQuadraticMatrix_canonicalWireEdges]

end SymPlGH.Algorithm.Pfaffian.Gaussian
