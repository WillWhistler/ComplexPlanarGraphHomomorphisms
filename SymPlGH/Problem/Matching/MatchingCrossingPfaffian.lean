module

public import SymPlGH.Algorithm.Pfaffian.MatchingChordInversionDecomposition
public import SymPlGH.Problem.Matching.MatchingInducedSelection

/-!
# Crossing-signed principal Pfaffian expansion

With every original edge directed from its smaller vertex label to its
larger one, the induced graph preserves that direction.  Its intrinsic
matching coefficients are exactly the parities of unordered pairs of
alternating matching chords, including for parallel edge occurrences.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

noncomputable section

theorem inducedEdgeFamily_forward_of_forward
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (hforward : ∀ row : Fin e,
      (edges row).source < (edges row).target)
    (row : Fin (activeEdgeSet edges active).card) :
    (inducedEdgeFamily edges active hactive row).source <
      (inducedEdgeFamily edges active hactive row).target := by
  let placement := activeVertexPlacement active hactive
  have hsource := inducedEdgeFamily_source edges active hactive row
  have htarget := inducedEdgeFamily_target edges active hactive row
  apply placement.lt_iff_lt.mp
  rw [hsource, htarget]
  exact hforward (activeEdgePlacement edges active row)

/-- One perfect induced selection has its intrinsic coefficient equal
to its precise alternating-chord sign. -/
theorem inducedMatchingCoefficient_eq_crossingParity
    {K : Type} [Field K] [CharZero K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (hforward : ∀ row : Fin e,
      (edges row).source < (edges row).target)
    (selected : Finset (Fin (activeEdgeSet edges active).card))
    (hperfect : IsPerfectSelection
      (inducedEdgeFamily edges active hactive) selected) :
    matchingCoefficient (inducedEdgeFamily edges active hactive) selected =
      (-1 : K) ^
        (matchingPairSlotCrossings
          (matchingCanonicalPermutation
            (inducedEdgeFamily edges active hactive)
            selected hperfect)).card := by
  rw [matchingCoefficient_eq_matchingSetSign
    (inducedEdgeFamily edges active hactive) selected hperfect]
  rw [matchingSetSign_eq_negOne_pow_chordCrossings
    (inducedEdgeFamily edges active hactive) selected hperfect
    (fun row _ => inducedEdgeFamily_forward_of_forward
      edges active hactive hforward row)]
  simp

/-- The sorted principal Pfaffian is the weighted sum over perfect
induced edge sets, with each sign computed by chord alternation in the
retained vertex order. No planar embedding is needed for the algebraic
expansion itself. -/
theorem pfaffianSet_eq_crossingSignedInducedMatchings
    {K : Type} [Field K] [CharZero K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (hforward : ∀ row : Fin e,
      (edges row).source < (edges row).target) :
    pfaffianSet (skewAdjacency edges) active =
      ∑ selected : {selected : Finset
          (Fin (activeEdgeSet edges active).card) //
          IsPerfectSelection
            (inducedEdgeFamily edges active hactive) selected},
        (-1 : K) ^
          (matchingPairSlotCrossings
            (matchingCanonicalPermutation
              (inducedEdgeFamily edges active hactive)
              selected.val selected.property)).card *
          ∏ row ∈ selected.val,
            (inducedEdgeFamily edges active hactive row).weight := by
  rw [pfaffianSet_skewAdjacency_eq_induced edges active hactive]
  rw [pfaffian_eq_signed_perfectSelections
    (inducedEdgeFamily edges active hactive)]
  apply Finset.sum_congr rfl
  intro selected _
  rw [inducedMatchingCoefficient_eq_crossingParity
    edges active hactive hforward selected.val selected.property]

end
end SymPlGH.GHStatement
