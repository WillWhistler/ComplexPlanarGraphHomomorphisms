module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationSign
public import SymPlGH.Algorithm.Pfaffian.GaussianPhysicalWireMatrix

/-!
# One signed perfect-matching expansion for local and wire edges

When the local and wire quadratic forms are represented by finite
labelled edge families, their matrix sum is the skew adjacency of the
concatenated family. The Pfaffian normalization theorem then
gives one term per perfect selected edge set, with its intrinsic
permutation-and-direction sign. This is a finite combinatorial target
for the remaining bijection with Fock occupations and local matchings.
The physical numeric edge lists produce exactly the same matrix.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open Finset
open scoped Classical

/-- Keep local and wire edge identities disjoint while preserving
their original order. -/
def combinedGaussianEdges
    {K : Type} {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m)) :
    Fin (localCount + wireCount) → Edge K (2 * m) :=
  Fin.addCases localEdges wireEdges

/-- The skew adjacency of the combined edges is the sum of the skew adjacencies of the local and
    wire edges. -/
theorem skewAdjacency_combinedGaussianEdges
    {K : Type} [AddCommGroup K]
    {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m)) :
    skewAdjacency (combinedGaussianEdges
      localEdges wireEdges) =
      skewAdjacency localEdges +
        skewAdjacency wireEdges := by
  ext i j
  simp [skewAdjacency, combinedGaussianEdges,
    Fin.sum_univ_add, Matrix.add_apply]

/-- The combined Gaussian matrix has exactly one weighted term per
perfect labelled local-or-wire edge set. There is no planarity or
Kasteleyn assumption: each term retains its intrinsic Pfaffian sign. -/
theorem pfaffian_local_add_wire_eq_signedSelections
    {K : Type} [Field K] [CharZero K]
    {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m)) :
    pfaffian
      (skewAdjacency localEdges +
        skewAdjacency wireEdges) =
      ∑ selected : {selected : Finset
          (Fin (localCount + wireCount)) //
          IsPerfectSelection
            (combinedGaussianEdges
              localEdges wireEdges) selected},
        ((matchingSetSign
          (combinedGaussianEdges localEdges wireEdges)
          selected.val selected.property : ℤ) : K) *
          ∏ edge ∈ selected.val,
            (combinedGaussianEdges
              localEdges wireEdges edge).weight := by
  rw [← skewAdjacency_combinedGaussianEdges,
    pfaffian_eq_signed_perfectSelections]
  apply Finset.sum_congr rfl
  intro selected _
  rw [matchingCoefficient_eq_matchingSetSign
    (combinedGaussianEdges localEdges wireEdges)
    selected.val selected.property]

/-- A finite labelled edge family written in the numeric format of
the physical skew-matrix TM2. -/
def physicalGaussianEdges
    {K : Type} {n edgeCount : ℕ}
    (edges : Fin edgeCount → Edge K n) :
    List (NumericWeightedEdge K) :=
  List.ofFn fun edge : Fin edgeCount =>
    (((edges edge).source.val,
      (edges edge).target.val),
      (edges edge).weight)

/-- The sparse quadratic matrix of the physical Gaussian edges is the skew adjacency matrix of the
    edges. -/
theorem sparseQuadraticMatrix_physicalGaussianEdges
    {K : Type} [Field K]
    {m edgeCount : ℕ}
    (edges : Fin edgeCount → Edge K (2 * m)) :
    sparseQuadraticMatrix m
      (physicalGaussianEdges edges) =
        skewAdjacency edges := by
  funext i j
  exact numericSkewCell_finEdges edges i j

end SymPlGH.Algorithm.Pfaffian.Gaussian
