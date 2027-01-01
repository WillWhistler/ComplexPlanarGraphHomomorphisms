module

public import SymPlGH.Algorithm.Pfaffian.MatchingChordEdgeIndex
public import SymPlGH.Problem.Matching.MatchingCrossingPfaffian

/-!
# Principal Pfaffians signed by selected edge-occurrence crossings

The chord count in this expansion uses the literal selected induced
edge IDs. This makes the result suitable for complete-chord and planar
matching encodings without exposing the canonical matching enumeration.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

noncomputable section

theorem inducedMatchingCoefficient_eq_strictEdgeCrossingParity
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
        (matchingStrictCrossingPairs
          (inducedEdgeFamily edges active hactive) selected).card := by
  rw [inducedMatchingCoefficient_eq_crossingParity
    edges active hactive hforward selected hperfect]
  rw [matchingPairSlotCrossings_card_eq_strictEdgeCrossings]

theorem pfaffianSet_eq_edgeCrossingSignedInducedMatchings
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
          (matchingStrictCrossingPairs
            (inducedEdgeFamily edges active hactive)
            selected.val).card *
          ∏ row ∈ selected.val,
            (inducedEdgeFamily edges active hactive row).weight := by
  rw [pfaffianSet_eq_crossingSignedInducedMatchings
    edges active hactive hforward]
  apply Finset.sum_congr rfl
  intro selected _
  rw [matchingPairSlotCrossings_card_eq_strictEdgeCrossings]

end
end SymPlGH.GHStatement
