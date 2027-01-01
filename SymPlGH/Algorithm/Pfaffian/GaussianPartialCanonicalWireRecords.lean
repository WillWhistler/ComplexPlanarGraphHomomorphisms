module

public import SymPlGH.Algorithm.Pfaffian.GaussianPartialCanonicalWire
public import SymPlGH.Algorithm.Pfaffian.GaussianPhysicalWireMatrix

/-!
# Physical cup records inside an augmented bordered matrix

The numeric wire-record producer lists only physical pairs. In the
augmented matrix, the absent auxiliary cup records have coefficient
zero. This identifies the sparse physical list with the canonical
wire matrix weighted by zero on auxiliary pairs.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open scoped Classical

/-- The full zero-auxiliary canonical list is the physical prefix
followed by records with zero weight. -/
theorem canonicalWireEdges_partial_split
    {K : Type} [Zero K]
    (physicalPairs auxiliaryPairs : ℕ)
    (weight : Fin physicalPairs → K) :
    canonicalWireEdges (physicalPairs + auxiliaryPairs)
      (partialCanonicalWireWeight weight) =
        canonicalWireEdges physicalPairs weight ++
          List.ofFn (fun pair : Fin auxiliaryPairs =>
            ((2 * (physicalPairs + pair.val),
              2 * (physicalPairs + pair.val) + 1), (0 : K))) := by
  unfold canonicalWireEdges
  rw [← List.ofFn_fin_append]
  apply List.ofFn_inj.mpr
  funext pair
  cases pair using Fin.addCases with
  | left pair => simp [partialCanonicalWireWeight]
  | right pair => simp [partialCanonicalWireWeight]

/-- A list of zero-weight records contributes the zero sparse skew
matrix regardless of its numeric endpoints. -/
theorem sparseQuadraticMatrix_zeroWeightedEdges
    {K : Type} [Field K]
    (m : ℕ) (edges : List (NumericWeightedEdge K))
    (hzero : ∀ edge ∈ edges, edge.2 = 0) :
    sparseQuadraticMatrix m edges = 0 := by
  funext i j
  simp only [sparseQuadraticMatrix, numericSkewCell]
  apply List.sum_eq_zero
  intro term hterm
  obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hterm
  simp [numericSkewEdgeTerm, hzero edge hedge]

/-- The numeric physical cup records represent the canonical wire
matrix on the full augmented range, with zero auxiliary cups. -/
theorem sparseQuadraticMatrix_canonicalWireEdges_partial
    {K : Type} [Field K]
    (physicalPairs auxiliaryPairs : ℕ)
    (weight : Fin physicalPairs → K) :
    sparseQuadraticMatrix (physicalPairs + auxiliaryPairs)
      (canonicalWireEdges physicalPairs weight) =
        canonicalWireMatrix (physicalPairs + auxiliaryPairs)
          (partialCanonicalWireWeight weight) := by
  have hzero : sparseQuadraticMatrix (physicalPairs + auxiliaryPairs)
      (List.ofFn (fun pair : Fin auxiliaryPairs =>
        ((2 * (physicalPairs + pair.val),
          2 * (physicalPairs + pair.val) + 1), (0 : K)))) = 0 := by
    apply sparseQuadraticMatrix_zeroWeightedEdges
    intro edge hedge
    obtain ⟨pair, rfl⟩ := List.mem_ofFn.mp hedge
    rfl
  rw [← sparseQuadraticMatrix_canonicalWireEdges
    (physicalPairs + auxiliaryPairs)
      (partialCanonicalWireWeight weight),
    canonicalWireEdges_partial_split,
    sparseQuadraticMatrix_append, hzero, add_zero]

end SymPlGH.Algorithm.Pfaffian.Gaussian
