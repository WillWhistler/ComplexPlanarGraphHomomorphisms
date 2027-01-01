module

public import SymPlGH.Algorithm.Pfaffian.NonzeroSupportPruning
public import SymPlGH.Algorithm.Pfaffian.MatchingMaskedPfaffianSupport

/-!
# Reference perfect matching by Pfaffian self-reduction

The selector performs at most `e + 1` full deletion sweeps over `e`
labelled edges. Every query is a masked Pfaffian. If the original
Pfaffian is nonzero, its result is a perfect edge set with nonzero
weight product. This theorem is independent of planarity.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- The Pfaffian of the skew matrix of the edges in the allowed set. -/
def matchingMaskedValue
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed : Finset (Fin e)) : K :=
  pfaffian (skewAdjacency (maskEdgeWeights edges allowed))

/-- A reference perfect matching found by Pfaffian self-reduction: delete edges one by one while
    the masked Pfaffian stays nonzero. -/
def selectReferenceMatching
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    Finset (Fin e) :=
  pruneNonzeroRounds (matchingMaskedValue edges) Finset.univ

private theorem maskEdgeWeights_univ
    {K : Type} [Zero K] {n e : ℕ}
    (edges : Fin e → Edge K n) :
    maskEdgeWeights edges Finset.univ = edges := by
  funext row
  rcases hrow : edges row with ⟨source, target, hdistinct, weight⟩
  simp [maskEdgeWeights, hrow]

/-- For an edge family with nonzero Pfaffian, the selected reference matching has nonzero masked
    value. -/
theorem selectReferenceMatching_nonzero
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (hnonzero : pfaffian (skewAdjacency edges) ≠ 0) :
    matchingMaskedValue edges
      (selectReferenceMatching edges) ≠ 0 := by
  apply pruneNonzeroRounds_nonzero
  simpa [matchingMaskedValue, maskEdgeWeights_univ] using hnonzero

/-- When the Pfaffian of the skew adjacency matrix is nonzero, the reference selector returns a
    perfect selection whose edge weights have nonzero product. -/
theorem selectReferenceMatching_perfect
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (hnonzero : pfaffian (skewAdjacency edges) ≠ 0) :
    IsPerfectSelection edges (selectReferenceMatching edges) ∧
      (∏ edge ∈ selectReferenceMatching edges,
        (edges edge).weight) ≠ 0 := by
  apply minimal_nonzero_maskedPfaffian_perfect
  · exact selectReferenceMatching_nonzero edges hnonzero
  · intro edge hedge
    exact pruneNonzeroRounds_minimal
      (matchingMaskedValue edges) Finset.univ edge hedge

end
end SymPlGH.Algorithm.Pfaffian
