module

public import SymPlGH.Algorithm.Pfaffian.MatchingSupportedReorientedCycleParity

/-!
# Reoriented signed Pfaffian from supported original-cycle parity

The cycle factors are constructed in the original edge graph. Their
direction products after a fixed edge reorientation suffice for the
signed Pfaffian identity without transporting the factors themselves.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

/-- A contributing reference matching fixes the global sign of the
reoriented Pfaffian under original-cycle direction parity. -/
theorem pfaffian_reorient_eq_referenceSign_mul_partition_of_negativeSupportedDirections
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool)
    (hnegative : HasNegativeSupportedReorientedDirections edges flip)
    (base : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hbaseWeight : (∏ row ∈ base, (edges row).weight) ≠ 0) :
    pfaffian (skewAdjacency (reorientEdges edges flip)) =
      ((orientationCharacter flip base *
        matchingSetSign edges base hbase : ℤ) : K) *
        normalizedMatchingPartition edges := by
  apply pfaffian_reorient_eq_sign_mul_partition_of_supported_setSigns
    edges flip
    (orientationCharacter flip base * matchingSetSign edges base hbase)
  intro selected hperfect hweight
  exact reorientedMatchingSetSign_constant_on_supported_of_negativeDirections
    edges flip hnegative selected base hperfect hbase hweight hbaseWeight

end
end SymPlGH.Algorithm.Pfaffian
