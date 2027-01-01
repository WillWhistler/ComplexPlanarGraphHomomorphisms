module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalCupMaskExpansion

/-!
# Canonical cup masks on every physical mode

The selected-wire mask in the Pfaffian expansion is a subset of cup
indices. On the physical `2m` mode order, wire occupation at an
arbitrary mode is exactly membership of its canonical pair index in
that subset. For a perfect matching, local coverage is the complement.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The pair index of the first mode of a pair is that pair. -/
@[simp] theorem canonicalPairIndex_blockFirst
    {m : ℕ} (pair : Fin m) :
    canonicalPairIndex (blockFirst pair) = pair := by
  apply Fin.ext
  simp [canonicalPairIndex, blockFirst]

/-- The canonical pair index of the second position of block `pair` is `pair`. -/
@[simp] theorem canonicalPairIndex_blockSecond
    {m : ℕ} (pair : Fin m) :
    canonicalPairIndex (blockSecond pair) = pair := by
  apply Fin.ext
  simp [canonicalPairIndex, blockSecond]
  omega

/-- Every mode is the first or the second position of its canonical pair. -/
theorem mode_eq_canonicalPair_endpoint
    {m : ℕ} (mode : Fin (2 * m)) :
    mode = blockFirst (canonicalPairIndex mode) ∨
      mode = blockSecond (canonicalPairIndex mode) := by
  have hpair : mode.val =
      2 * (canonicalPairIndex mode).val ∨
      mode.val = 2 * (canonicalPairIndex mode).val + 1 := by
    dsimp [canonicalPairIndex]
    omega
  rcases hpair with hfirst | hsecond
  · left
    apply Fin.ext
    simpa only [blockFirst] using hfirst
  · right
    apply Fin.ext
    simpa only [blockSecond] using hsecond

/-- Every physical mode's selected-wire bit is read from the one
canonical pair mask, including when parallel local edges are present. -/
theorem selectedCanonicalWireAt_iff_pair_mem
    {K : Type} {m localCount : ℕ}
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m)))
    (mode : Fin (2 * m)) :
    SelectedWireAt (canonicalWireEdgeFamily m weight)
      selected mode ↔
        canonicalPairIndex mode ∈
          selectedCanonicalWirePairs selected := by
  rcases mode_eq_canonicalPair_endpoint mode with hfirst | hsecond
  · rw [hfirst, selectedCanonicalWireAt_first_iff,
      canonicalPairIndex_blockFirst,
      selectedCanonicalWirePairs_mem_iff]
  · rw [hsecond, selectedCanonicalWireAt_second_iff,
      canonicalPairIndex_blockSecond,
      selectedCanonicalWirePairs_mem_iff]

/-- Every locally paired mode lies outside the selected wire mask,
and every mode outside it is locally paired. -/
theorem perfectSelection_local_iff_pair_not_mem
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m)))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight)) selected)
    (mode : Fin (2 * m)) :
    SelectedLocalAt localEdges selected mode ↔
      canonicalPairIndex mode ∉
        selectedCanonicalWirePairs selected := by
  rw [perfectSelection_local_iff_not_wire
    localEdges (canonicalWireEdgeFamily m weight)
      selected hperfect mode,
    selectedCanonicalWireAt_iff_pair_mem]

end SymPlGH.Algorithm.Pfaffian.Gaussian
