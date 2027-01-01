module

public import SymPlGH.Algorithm.Pfaffian.MatchingRelativeOrientation

/-!
# Pfaffian sign equations on contributing matchings

A zero-weight perfect selection contributes zero to both the signed
Pfaffian expansion and the unsigned matching partition. The Kasteleyn
orientation only needs to correct signs on perfect selections with
nonzero weight product. This is essential when a graph extracted from a
Holant code has loop rows represented by zero-weight placeholder edges.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Constant reoriented coefficients on contributing selections suffice
for the signed matching-partition identity. -/
theorem pfaffian_reorient_eq_sign_mul_partition_of_supported_coefficients
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (flip : Fin e → Bool) (sign : K)
    (hconstant : ∀ selected : Finset (Fin e),
      ∀ _hperfect : IsPerfectSelection edges selected,
        (∏ row ∈ selected, (edges row).weight) ≠ 0 →
          (orientationCharacter flip selected : K) *
            matchingCoefficient edges selected = sign) :
    pfaffian (skewAdjacency (reorientEdges edges flip)) =
      sign * normalizedMatchingPartition edges := by
  rw [← normalizedMatchingPartition_reorient edges flip]
  apply pfaffian_eq_sign_mul_normalizedMatchingPartition_of_supported_coefficients
    (reorientEdges edges flip) sign
  intro selected hperfect hweight
  have hperfectBase : IsPerfectSelection edges selected :=
    (isPerfectSelection_reorient_iff edges flip selected).mp hperfect
  have hweightBase : (∏ row ∈ selected, (edges row).weight) ≠ 0 := by
    simpa only [reorientEdges_weight] using hweight
  rw [matchingCoefficient_reorient]
  exact hconstant selected hperfectBase hweightBase

/-- The supported orientation equation can be stated with the intrinsic
integer sign of each labelled perfect edge set. -/
theorem pfaffian_reorient_eq_sign_mul_partition_of_supported_setSigns
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (flip : Fin e → Bool) (sign : ℤ)
    (hconstant : ∀ selected : Finset (Fin e),
      ∀ hperfect : IsPerfectSelection edges selected,
        (∏ row ∈ selected, (edges row).weight) ≠ 0 →
          orientationCharacter flip selected *
            matchingSetSign edges selected hperfect = sign) :
    pfaffian (skewAdjacency (reorientEdges edges flip)) =
      (sign : K) * normalizedMatchingPartition edges := by
  apply pfaffian_reorient_eq_sign_mul_partition_of_supported_coefficients
    edges flip (sign : K)
  intro selected hperfect hweight
  rw [matchingCoefficient_eq_matchingSetSign edges selected hperfect]
  exact_mod_cast hconstant selected hperfect hweight

/-- If no perfect selection has nonzero weight, both the Pfaffian and
matching partition vanish under every reorientation. -/
theorem pfaffian_reorient_eq_zero_of_no_supported_selection
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (flip : Fin e → Bool)
    (hnone : ∀ selected : Finset (Fin e),
      IsPerfectSelection edges selected →
        (∏ row ∈ selected, (edges row).weight) = 0) :
    pfaffian (skewAdjacency (reorientEdges edges flip)) = 0 ∧
      normalizedMatchingPartition edges = 0 := by
  have hpartition : normalizedMatchingPartition edges = 0 := by
    rw [normalizedMatchingPartition_eq_perfectSelections]
    apply Finset.sum_eq_zero
    intro selected _
    exact hnone selected.val selected.property
  refine ⟨?_, hpartition⟩
  rw [pfaffian_reorient_eq_sign_mul_partition_of_supported_coefficients
    edges flip 1]
  · simp [hpartition]
  · intro selected hperfect hweight
    exact False.elim (hweight (hnone selected hperfect))

end
end SymPlGH.Algorithm.Pfaffian
